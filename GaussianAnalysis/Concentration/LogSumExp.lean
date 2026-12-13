module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Log-sum-exp: convexity, gradient, and a lower bound by the distance to a good set

For a nonempty finite index set `s`, vectors `v i` of a real Hilbert space and reals `l`, `c`, the
average `R(g) = 𝔼_{i ∈ s} exp(l ⟪v_i, g⟫ - c)` is positive and smooth, `log R` is convex, and
`‖∇ log R(g)‖² = l² H(g) / R(g)²` with `H(g) = 𝔼_{i,j ∈ s} ⟪v_i, v_j⟫ e_i(g) e_j(g)`. A positive
function with convex differentiable logarithm is at least `r exp(-D dist(g, A))` when it is at
least `r` with gradient of `log` at most `D` on a nonempty set `A`. This is the deterministic half
of the concentration lower tail for log partition functions.

Origin: Run 063 (T1), Run 085 (pos_T1), Run 087 (restated over any finite index set and any real
Hilbert space).
-/

open scoped BigOperators InnerProductSpace

public section

namespace GaussianAnalysis

/-- Hölder for two positive families with weights `a + b = 1`, from weighted AM-GM. -/
private lemma sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) (X Y : ι → ℝ)
    (hX : ∀ i ∈ s, 0 < X i) (hY : ∀ i ∈ s, 0 < Y i) (hs : s.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∑ i ∈ s, X i ^ a * Y i ^ b ≤ (∑ i ∈ s, X i) ^ a * (∑ i ∈ s, Y i) ^ b := by
  set SX := ∑ i ∈ s, X i
  set SY := ∑ i ∈ s, Y i
  have hSX : 0 < SX := Finset.sum_pos hX hs
  have hSY : 0 < SY := Finset.sum_pos hY hs
  have hK : 0 < SX ^ a * SY ^ b :=
    mul_pos (Real.rpow_pos_of_pos hSX a) (Real.rpow_pos_of_pos hSY b)
  have hterm : ∀ i ∈ s, X i ^ a * Y i ^ b ≤
      SX ^ a * SY ^ b * (a * (X i / SX) + b * (Y i / SY)) := by
    intro i hi
    have h1 : X i ^ a * Y i ^ b = SX ^ a * SY ^ b * ((X i / SX) ^ a * (Y i / SY) ^ b) := by
      rw [Real.div_rpow (hX i hi).le hSX.le, Real.div_rpow (hY i hi).le hSY.le]
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (Real.geom_mean_le_arith_mean2_weighted ha hb (div_nonneg (hX i hi).le hSX.le)
        (div_nonneg (hY i hi).le hSY.le) hab) hK.le
  calc ∑ i ∈ s, X i ^ a * Y i ^ b
      ≤ ∑ i ∈ s, SX ^ a * SY ^ b * (a * (X i / SX) + b * (Y i / SY)) :=
        Finset.sum_le_sum hterm
    _ = SX ^ a * SY ^ b * (a * (SX / SX) + b * (SY / SY)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.sum_div]
    _ = SX ^ a * SY ^ b := by
        rw [div_self hSX.ne', div_self hSY.ne', mul_one, mul_one, hab, mul_one]

/-- Log-sum-exp over a nonempty finite index set: positivity, smoothness, convexity of the
logarithm, and the squared norm of its gradient. -/
theorem logSumExp_pos_contDiff_convexOn_norm_gradient_sq {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (hs : s.Nonempty) (v : ι → E) (l c : ℝ) :
    let R : E → ℝ := fun g => 𝔼 i ∈ s, Real.exp (l * ⟪v i, g⟫_ℝ - c)
    let H : E → ℝ := fun g => 𝔼 i ∈ s, 𝔼 j ∈ s,
      ⟪v i, v j⟫_ℝ * Real.exp (l * ⟪v i, g⟫_ℝ - c) * Real.exp (l * ⟪v j, g⟫_ℝ - c)
    (∀ g, 0 < R g) ∧ ContDiff ℝ ⊤ R ∧ ConvexOn ℝ Set.univ (fun g => Real.log (R g)) ∧
      ∀ g, ‖gradient (fun h => Real.log (R h)) g‖ ^ 2 = l ^ 2 * H g / R g ^ 2 := by
  intro R H
  set e : ι → E → ℝ := fun i g => Real.exp (l * ⟪v i, g⟫_ℝ - c) with he
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hRsum : ∀ g, R g = (∑ i ∈ s, e i g) / s.card := fun g =>
    Finset.expect_eq_sum_div_card s _
  have hSpos : ∀ g, 0 < ∑ i ∈ s, e i g := fun g =>
    Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  have hRpos : ∀ g, 0 < R g := fun g => by
    rw [hRsum]; exact div_pos (hSpos g) hn
  refine ⟨hRpos, ?_, ?_, ?_⟩
  · -- smoothness
    have : R = fun g => (∑ i ∈ s, e i g) / s.card := funext hRsum
    rw [this]
    refine ContDiff.div_const (ContDiff.sum fun i _ => ?_) _
    exact Real.contDiff_exp.comp
      ((contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).sub contDiff_const)
  · -- convexity of the logarithm
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hsplit : ∀ i, e i (a • x + b • y) = e i x ^ a * e i y ^ b := by
      intro i
      simp only [he]
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination c * hab
    have hmain : R (a • x + b • y) ≤ R x ^ a * R y ^ b := by
      rw [hRsum, hRsum x, hRsum y]
      simp_rw [hsplit]
      rw [Real.div_rpow (hSpos x).le hn.le, Real.div_rpow (hSpos y).le hn.le]
      have hnab : (s.card : ℝ) ^ a * (s.card : ℝ) ^ b = s.card := by
        rw [← Real.rpow_add hn, hab, Real.rpow_one]
      have hH := sum_rpow_mul_rpow_le s (fun i => e i x) (fun i => e i y)
        (fun i _ => Real.exp_pos _) (fun i _ => Real.exp_pos _) hs ha hb hab
      calc (∑ i ∈ s, e i x ^ a * e i y ^ b) / s.card
          ≤ (∑ i ∈ s, e i x) ^ a * (∑ i ∈ s, e i y) ^ b / s.card :=
            div_le_div_of_nonneg_right hH hn.le
        _ = (∑ i ∈ s, e i x) ^ a / (s.card : ℝ) ^ a *
              ((∑ i ∈ s, e i y) ^ b / (s.card : ℝ) ^ b) := by
            rw [div_mul_div_comm, hnab]
    calc Real.log (R (a • x + b • y))
        ≤ Real.log (R x ^ a * R y ^ b) := Real.log_le_log (hRpos _) hmain
      _ = a • Real.log (R x) + b • Real.log (R y) := by
          rw [Real.log_mul (Real.rpow_pos_of_pos (hRpos x) a).ne'
            (Real.rpow_pos_of_pos (hRpos y) b).ne', Real.log_rpow (hRpos x),
            Real.log_rpow (hRpos y), smul_eq_mul, smul_eq_mul]
  · -- the gradient
    intro g
    set w : E := ∑ i ∈ s, (l * e i g) • v i with hw
    have hdi : ∀ i, HasFDerivAt (e i) (e i g • (l • innerSL ℝ (v i))) g := by
      intro i
      have h1 : HasFDerivAt (fun h => l * ⟪v i, h⟫_ℝ - c) (l • innerSL ℝ (v i)) g := by
        have := ((innerSL ℝ (v i)).hasFDerivAt (x := g)).const_mul l
        simpa using this.sub_const c
      exact h1.exp
    have hS : HasFDerivAt (fun h => ∑ i ∈ s, e i h) (innerSL ℝ w) g := by
      have := HasFDerivAt.fun_sum (u := s) (fun i _ => hdi i)
      convert this using 1
      ext y
      simp [hw]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hR' : HasFDerivAt R ((s.card : ℝ)⁻¹ • innerSL ℝ w) g := by
      have : R = fun h => (∑ i ∈ s, e i h) * (s.card : ℝ)⁻¹ :=
        funext fun h => by rw [hRsum, div_eq_mul_inv]
      rw [this]
      exact hS.mul_const _
    have hL : HasFDerivAt (fun h => Real.log (R h))
        ((R g)⁻¹ • ((s.card : ℝ)⁻¹ • innerSL ℝ w)) g := hR'.log (hRpos g).ne'
    have hG : HasGradientAt (fun h => Real.log (R h)) ((∑ i ∈ s, e i g)⁻¹ • w) g := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hL using 1
      ext y
      rw [hRsum g]
      simp [InnerProductSpace.toDual_apply_apply]
      field_simp
    rw [hG.gradient]
    have hH : H g = (∑ i ∈ s, ∑ j ∈ s, ⟪v i, v j⟫_ℝ * e i g * e j g) / (s.card : ℝ) ^ 2 := by
      simp only [H, Finset.expect_eq_sum_div_card, ← Finset.sum_div]
      rw [div_div, sq]
    rw [hH, hRsum g, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos (hSpos g),
      ← real_inner_self_eq_norm_sq, hw, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    have hS0 := (hSpos g).ne'
    field_simp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- If `R > 0` has a convex differentiable logarithm, and on a nonempty set `A` it is at least
`r` with `‖∇ log R‖ ≤ D`, then `R(g) ≥ r exp(-D dist(g, A))` everywhere. No closest point of
`A` is assumed. -/
theorem mul_exp_neg_mul_infDist_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∀ (R : E → ℝ), (∀ g, 0 < R g) → Differentiable ℝ (fun g => Real.log (R g)) →
    ConvexOn ℝ Set.univ (fun g => Real.log (R g)) →
    ∀ (A : Set E) (r D : ℝ), A.Nonempty →
    (∀ a ∈ A, r ≤ R a ∧ ‖gradient (fun h => Real.log (R h)) a‖ ≤ D) →
    ∀ g, r * Real.exp (-D * Metric.infDist g A) ≤ R g := by
  intro R hR hd hc A r D hA hgood g
  set f : E → ℝ := fun g => Real.log (R g) with hf
  -- the supporting hyperplane inequality at every point
  have hsupp : ∀ a, f a + ⟪gradient f a, g - a⟫_ℝ ≤ f g := by
    intro a
    have hφc : ConvexOn ℝ Set.univ (f ∘ AffineMap.lineMap (k := ℝ) a g) := by
      simpa using hc.comp_affineMap (AffineMap.lineMap (k := ℝ) a g)
    have hφd : HasDerivAt (f ∘ AffineMap.lineMap (k := ℝ) a g) (fderiv ℝ f a (g - a)) 0 := by
      have h1 : HasFDerivAt f (fderiv ℝ f a) (AffineMap.lineMap (k := ℝ) a g (0 : ℝ)) := by
        simpa using (hd a).hasFDerivAt
      exact h1.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
    have hsl := hφc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hφd
    have hgr : ⟪gradient f a, g - a⟫_ℝ = fderiv ℝ f a (g - a) := by
      simp [gradient, InnerProductSpace.toDual_symm_apply]
    rw [hgr, map_sub]
    simp [slope_def_field] at hsl
    linarith
  obtain ⟨a₀, ha₀⟩ := hA
  have hD : 0 ≤ D := (norm_nonneg _).trans (hgood a₀ ha₀).2
  rcases le_or_gt r 0 with hr | hr
  · exact (mul_nonpos_of_nonpos_of_nonneg hr (Real.exp_pos _).le).trans (hR g).le
  have hkey : ∀ a ∈ A, Real.log r - f g ≤ D * dist g a := by
    intro a ha
    have h1 : Real.log r ≤ f a := Real.log_le_log hr (hgood a ha).1
    have h2 : -(‖gradient f a‖ * ‖g - a‖) ≤ ⟪gradient f a, g - a⟫_ℝ :=
      neg_le_of_abs_le (abs_real_inner_le_norm (gradient f a) (g - a))
    have h3 : ‖gradient f a‖ * ‖g - a‖ ≤ D * ‖g - a‖ :=
      mul_le_mul_of_nonneg_right (hgood a ha).2 (norm_nonneg _)
    rw [dist_eq_norm]
    linarith [hsupp a]
  have hinf : Real.log r - f g ≤ D * Metric.infDist g A := by
    rcases hD.lt_or_eq with hDpos | hD0
    · have : (Real.log r - f g) / D ≤ Metric.infDist g A := by
        rw [Metric.le_infDist ⟨a₀, ha₀⟩]
        intro a ha
        rw [div_le_iff₀ hDpos, mul_comm]
        exact hkey a ha
      rwa [div_le_iff₀ hDpos, mul_comm] at this
    · subst hD0
      simpa using hkey a₀ ha₀
  calc r * Real.exp (-D * Metric.infDist g A)
      = Real.exp (Real.log r - D * Metric.infDist g A) := by
        rw [Real.exp_sub, Real.exp_log hr, neg_mul, Real.exp_neg, div_eq_mul_inv]
    _ ≤ Real.exp (f g) := Real.exp_le_exp.mpr (by linarith)
    _ = R g := Real.exp_log (hR g)

end GaussianAnalysis

end
