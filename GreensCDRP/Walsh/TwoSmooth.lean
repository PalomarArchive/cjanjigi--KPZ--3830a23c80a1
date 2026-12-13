module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import GreensCDRP.Walsh.SmoothMomentDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# W8b: 2-smoothness of `L^p`

Regularize the moment, estimate its second derivative by Hölder, and remove the
regularization by dominated convergence.
-/

public section
noncomputable section

namespace GreensCDRP

open MeasureTheory

private theorem square_rpow (x p : ℝ) : (x ^ 2) ^ (p / 2) = |x| ^ p := by
  rw [← sq_abs x, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg x)]
  congr 1
  ring

private theorem memLp_of_integrable_power {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (r : ℝ) (hr : 0 < r) (f : Ω → ℝ)
    (hf : AEStronglyMeasurable f P) (hf0 : ∀ ω, 0 ≤ f ω)
    (hI : Integrable (fun ω => f ω ^ r) P) : MemLp f (ENNReal.ofReal r) P := by
  apply (integrable_norm_rpow_iff hf (by positivity) ENNReal.ofReal_ne_top).mp
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 _), ENNReal.toReal_ofReal hr.le] using hI

private theorem holder_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (p : ℝ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε)
    (X d : Ω → ℝ) (hX : AEStronglyMeasurable X P)
    (hd : MemLp d (ENNReal.ofReal p) P)
    (hI : Integrable (fun ω => (X ω ^ 2 + ε) ^ (p / 2)) P) :
    (∫ ω, (X ω ^ 2 + ε) ^ (p / 2 - 1) * d ω ^ 2 ∂P) ≤
      (∫ ω, (X ω ^ 2 + ε) ^ (p / 2) ∂P) ^ (1 - 2 / p) *
        (∫ ω, |d ω| ^ p ∂P) ^ (2 / p) := by
  rcases eq_or_lt_of_le hp with heq | hlt
  · subst p
    simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), sub_self,
      Real.rpow_zero, one_mul, Real.rpow_one, Real.rpow_two, sq_abs]
    exact le_rfl
  · have hp0 : 0 < p := by linarith
    have hp2 : 0 < p - 2 := by linarith
    let r := p / (p - 2)
    let s := p / 2
    have hr : 0 < r := div_pos hp0 hp2
    have hs : 0 < s := div_pos hp0 (by norm_num)
    have hexp : (p / 2 - 1) * r = p / 2 := by dsimp [r]; field_simp
    have hconj : r.HolderConjugate s := by
      apply Real.holderConjugate_iff.mpr
      constructor
      · dsimp [r]; apply (lt_div_iff₀ hp2).mpr; linarith
      · dsimp [r, s]; field_simp; ring
    have hB (ω : Ω) : 0 < X ω ^ 2 + ε := by positivity
    have hf : MemLp (fun ω => (X ω ^ 2 + ε) ^ (p / 2 - 1))
        (ENNReal.ofReal r) P := by
      apply memLp_of_integrable_power P r hr _
        (show AEStronglyMeasurable _ P from by fun_prop (disch := linarith))
        (fun ω => Real.rpow_nonneg (hB ω).le _)
      convert hI using 1
      ext ω
      rw [← Real.rpow_mul (hB ω).le, hexp]
    have hg : MemLp (fun ω => d ω ^ 2) (ENNReal.ofReal s) P := by
      apply memLp_of_integrable_power P s hs _
        (show AEStronglyMeasurable _ P from by
          have hdm := hd.aestronglyMeasurable
          fun_prop)
        (fun ω => sq_nonneg _)
      have hdi := hd.integrable_norm_rpow'
      convert hdi using 1
      ext ω
      rw [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le]
      exact square_rpow (d ω) p
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hB ω).le (p / 2 - 1))
      (Filter.Eventually.of_forall fun ω => sq_nonneg (d ω)) hf hg
    have hpow : (fun ω => ((X ω ^ 2 + ε) ^ (p / 2 - 1)) ^ r) =
        (fun ω => (X ω ^ 2 + ε) ^ (p / 2)) := by
      funext ω
      rw [← Real.rpow_mul (hB ω).le, hexp]
    have hdpow : (fun ω => (d ω ^ 2) ^ s) = (fun ω => |d ω| ^ p) := by
      funext ω
      exact square_rpow (d ω) p
    rw [hpow, hdpow] at hh
    have hrinv : 1 / r = 1 - 2 / p := by dsimp [r]; field_simp
    have hsinv : 1 / s = 2 / p := by dsimp [s]; field_simp
    rwa [hrinv, hsinv] at hh

private theorem taylor_bound (q q₁ q₂ : ℝ → ℝ) (C : ℝ)
    (hq : ∀ u, HasDerivAt q (q₁ u) u)
    (hq₁ : ∀ u, HasDerivAt q₁ (q₂ u) u)
    (hq₂ : ∀ u, q₂ u ≤ 2 * C) (hz : q₁ 0 = 0) : q 1 ≤ q 0 + C := by
  let g := fun u => q u - C * u ^ 2
  let g₁ := fun u => q₁ u - 2 * C * u
  have hg₁ (u : ℝ) : HasDerivAt g₁ (q₂ u - 2 * C) u := by
    convert! (hq₁ u).sub ((hasDerivAt_id u).const_mul (2 * C)) using 1
    simp
  have hanti : Antitone g₁ := antitone_of_hasDerivAt_nonpos hg₁ (fun u => by
    change q₂ u - 2 * C ≤ 0
    linarith [hq₂ u])
  have hg (u : ℝ) : HasDerivAt g (g₁ u) u := by
    convert! (hq u).sub (((hasDerivAt_id u).pow 2).const_mul C) using 1
    simp [g₁]
    ring
  have hanti_g : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      ((continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt).continuousOn)
      (fun u _ => (hg u).hasDerivWithinAt)
    intro u hu
    have hu0 : 0 ≤ u := (interior_subset hu).1
    have ht := hanti hu0
    simpa only [g₁, hz, mul_zero, sub_zero] using ht
  have ht := hanti_g (by simp) (by simp) (by norm_num : (0 : ℝ) ≤ 1)
  dsimp [g] at ht
  norm_num at ht
  linarith

private theorem regularized_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (hP : P ≠ 0)
    (hm : m ≤ mΩ) (p : ℝ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε)
    (a d : Ω → ℝ) (ha : StronglyMeasurable[m] a)
    (haL : MemLp a (ENNReal.ofReal p) P) (hdL : MemLp d (ENNReal.ofReal p) P)
    (hd : P[d | m] =ᵐ[P] 0) :
    (∫ ω, ((a ω + d ω) ^ 2 + ε) ^ (p / 2) ∂P) ^ (2 / p) ≤
      (∫ ω, (a ω ^ 2 + ε) ^ (p / 2) ∂P) ^ (2 / p) +
        (p - 1) * (∫ ω, |d ω| ^ p ∂P) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  let B := fun u ω => (a ω + u * d ω) ^ 2 + ε
  let h := fun u => ∫ ω, B u ω ^ (p / 2) ∂P
  let h₁ := fun u => ∫ ω, p * B u ω ^ (p / 2 - 1) * (a ω + u * d ω) * d ω ∂P
  let h₂ := fun u => ∫ ω, p * ((p - 2) * B u ω ^ (p / 2 - 2) *
    (a ω + u * d ω) ^ 2 + B u ω ^ (p / 2 - 1)) * d ω ^ 2 ∂P
  let D := (∫ ω, |d ω| ^ p ∂P) ^ (2 / p)
  have hB (u : ℝ) (ω : Ω) : 0 < B u ω := by dsimp [B]; positivity
  have hdata (u : ℝ) := hasDerivAt_integral_rpow_sq_add_mul P p hp ε hε a d haL hdL u
  have hI (u : ℝ) := integrable_rpow_sq_add_mul_derivs P p hp ε hε a d haL hdL u
  have hh (u : ℝ) : HasDerivAt h (h₁ u) u := (hdata u).2.1
  have hh₁ (u : ℝ) : HasDerivAt h₁ (h₂ u) u := (hdata u).2.2
  have hhpos (u : ℝ) : 0 < h u := by
    apply (integral_pos_iff_support_of_nonneg (fun ω =>
      (Real.rpow_pos_of_pos (hB u ω) (p / 2)).le) (hI u).1).mpr
    have hs : Function.support (fun ω => B u ω ^ (p / 2)) = Set.univ := by
      ext ω
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (Real.rpow_pos_of_pos (hB u ω) _).ne'
    rw [hs]
    exact Measure.measure_univ_pos.mpr hP
  have hz : h₁ 0 = 0 := by
    let φ := fun ω => p * (a ω ^ 2 + ε) ^ (p / 2 - 1) * a ω
    have hφ : StronglyMeasurable[m] φ := by
      apply Continuous.comp_stronglyMeasurable (g := fun x : ℝ =>
        p * (x ^ 2 + ε) ^ (p / 2 - 1) * x) _ ha
      fun_prop (disch := linarith)
    have hφd : Integrable (φ * d) P := by
      simpa only [φ, Pi.mul_apply, zero_mul, add_zero, B] using! (hI 0).2.1
    have hdI : Integrable d P := hdL.integrable (by
      exact ENNReal.one_le_ofReal.mpr (by linarith))
    have hc := condExp_mul_of_stronglyMeasurable_left hφ hφd hdI
    have hc0 : P[φ * d | m] =ᵐ[P] 0 := by
      filter_upwards [hc, hd] with ω hω hdω
      simp only [Pi.mul_apply, hdω, Pi.zero_apply, mul_zero] at hω ⊢
      exact hω
    calc
      h₁ 0 = ∫ ω, (φ * d) ω ∂P := by simp only [h₁, B, φ, zero_mul, add_zero, Pi.mul_apply]
      _ = ∫ ω, P[φ * d | m] ω ∂P := (integral_condExp hm).symm
      _ = 0 := by rw [integral_congr_ae hc0]; simp only [Pi.zero_apply, integral_zero]
  have hsecond (u : ℝ) : h₂ u ≤ p * (p - 1) * h u ^ (1 - 2 / p) * D := by
    let F := fun ω => B u ω ^ (p / 2 - 1) * d ω ^ 2
    have hFlo (ω : Ω) : 0 ≤ F ω := by dsimp [F]; positivity
    have hIlow (ω : Ω) : p * F ω ≤ p * ((p - 2) * B u ω ^ (p / 2 - 2) *
        (a ω + u * d ω) ^ 2 + B u ω ^ (p / 2 - 1)) * d ω ^ 2 := by
      have hr : 0 ≤ (p - 2) * B u ω ^ (p / 2 - 2) * (a ω + u * d ω) ^ 2 := by
        apply mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (hB u ω).le _)) (sq_nonneg _)
      dsimp [F]
      nlinarith [mul_nonneg (mul_nonneg hp0.le hr) (sq_nonneg (d ω))]
    have hFI : Integrable F P := by
      apply ((hI u).2.2.const_mul (1 / p)).mono'
        (show AEStronglyMeasurable F P from by
          dsimp [F, B]
          have ham := haL.aestronglyMeasurable
          have hdm := hdL.aestronglyMeasurable
          fun_prop (disch := linarith))
      exact Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hFlo ω)]
        change F ω ≤ (1 / p) *
          (p * ((p - 2) * B u ω ^ (p / 2 - 2) * (a ω + u * d ω) ^ 2 +
            B u ω ^ (p / 2 - 1)) * d ω ^ 2)
        calc
          F ω ≤ (p * ((p - 2) * B u ω ^ (p / 2 - 2) * (a ω + u * d ω) ^ 2 +
              B u ω ^ (p / 2 - 1)) * d ω ^ 2) / p :=
            (le_div_iff₀ hp0).mpr (by simpa only [mul_comm (F ω) p] using hIlow ω)
          _ = _ := by ring
    have hupper (ω : Ω) : p * ((p - 2) * B u ω ^ (p / 2 - 2) *
        (a ω + u * d ω) ^ 2 + B u ω ^ (p / 2 - 1)) * d ω ^ 2 ≤
        (p * (p - 1)) * F ω := by
      have hlow : B u ω ^ (p / 2 - 2) * (a ω + u * d ω) ^ 2 ≤ B u ω ^ (p / 2 - 1) := by
        calc
          _ ≤ B u ω ^ (p / 2 - 2) * B u ω := mul_le_mul_of_nonneg_left
            (by dsimp [B]; linarith) (Real.rpow_nonneg (hB u ω).le _)
          _ = _ := by rw [← Real.rpow_add_one (hB u ω).ne']; congr 1; ring
      have ht := mul_le_mul_of_nonneg_left hlow (show 0 ≤ p - 2 by linarith)
      dsimp [F]
      nlinarith [mul_nonneg (show 0 ≤ p by linarith)
        (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (d ω)))]
    have hmono := integral_mono (hI u).2.2 (hFI.const_mul (p * (p - 1))) hupper
    rw [integral_const_mul] at hmono
    have hhold := holder_bound P p hp ε hε (fun ω => a ω + u * d ω) d
      (haL.aestronglyMeasurable.add (hdL.aestronglyMeasurable.const_mul u)) hdL (hI u).1
    calc
      h₂ u ≤ (p * (p - 1)) * ∫ ω, F ω ∂P := hmono
      _ ≤ (p * (p - 1)) * (h u ^ (1 - 2 / p) * D) :=
        mul_le_mul_of_nonneg_left hhold (mul_nonneg hp0.le (by linarith))
      _ = _ := by ring
  let q := fun u => h u ^ (2 / p)
  let q₁ := fun u => (2 / p) * h u ^ (2 / p - 1) * h₁ u
  let q₂ := fun u => (2 / p) * (2 / p - 1) * h u ^ (2 / p - 2) * h₁ u ^ 2 +
    (2 / p) * h u ^ (2 / p - 1) * h₂ u
  have hq (u : ℝ) : HasDerivAt q (q₁ u) u := by
    convert (hh u).rpow_const (p := 2 / p) (Or.inl (hhpos u).ne') using 1
    ring
  have hq₁ (u : ℝ) : HasDerivAt q₁ (q₂ u) u := by
    convert (((hh u).rpow_const (p := 2 / p - 1)
      (Or.inl (hhpos u).ne')).const_mul (2 / p)).mul (hh₁ u) using 1
    dsimp [q₂]
    have he : 2 / p - 1 - 1 = 2 / p - 2 := by ring
    rw [he]
    ring
  have hq₂ (u : ℝ) : q₂ u ≤ 2 * ((p - 1) * D) := by
    have he : 2 / p - 1 ≤ 0 := by apply sub_nonpos.mpr; exact (div_le_one hp0).mpr hp
    have hneg : (2 / p) * (2 / p - 1) * h u ^ (2 / p - 2) * h₁ u ^ 2 ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) he)
          (Real.rpow_nonneg (hhpos u).le _)
      · exact sq_nonneg _
    calc
      q₂ u ≤ (2 / p) * h u ^ (2 / p - 1) * h₂ u := by dsimp [q₂]; linarith
      _ ≤ (2 / p) * h u ^ (2 / p - 1) *
          (p * (p - 1) * h u ^ (1 - 2 / p) * D) :=
        mul_le_mul_of_nonneg_left (hsecond u) (by positivity)
      _ = 2 * ((p - 1) * D) := by
        calc
          _ = ((2 / p) * p) * (p - 1) *
              (h u ^ (2 / p - 1) * h u ^ (1 - 2 / p)) * D := by ring
          _ = _ := by rw [← Real.rpow_add (hhpos u)]; simp [hp0.ne']; ring
  have hqz : q₁ 0 = 0 := by dsimp [q₁]; rw [hz, mul_zero]
  have ht := taylor_bound q q₁ q₂ ((p - 1) * D) hq hq₁ hq₂ hqz
  simpa only [q, h, B, D, one_mul, zero_mul, add_zero] using ht

private theorem norm_square_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (p : ℝ) (hp : 0 < p) (f : Ω → ℝ)
    (hf : MemLp f (ENNReal.ofReal p) P) :
    eLpNorm f (ENNReal.ofReal p) P ^ 2 =
      ENNReal.ofReal ((∫ ω, |f ω| ^ p ∂P) ^ (2 / p)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top]
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le]
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [← Real.rpow_mul_natCast (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) ]
  congr 1
  simp [div_eq_mul_inv, mul_comm]

/-- W8b. `‖a + d‖_p² ≤ ‖a‖_p² + (p - 1)‖d‖_p²` for `a` `m`-measurable and `𝔼[d | m] = 0`. -/
theorem eLpNorm_add_sq_le_of_condExp_eq_zero {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (hm : m ≤ mΩ) (p : ℝ)
    (hp : 2 ≤ p) (a d : Ω → ℝ) (ha : StronglyMeasurable[m] a)
    (haL : MemLp a (ENNReal.ofReal p) P) (hdL : MemLp d (ENNReal.ofReal p) P)
    (hd : P[d | m] =ᵐ[P] 0) :
    eLpNorm (a + d) (ENNReal.ofReal p) P ^ 2 ≤
      eLpNorm a (ENNReal.ofReal p) P ^ 2 +
        ENNReal.ofReal (p - 1) * eLpNorm d (ENNReal.ofReal p) P ^ 2 := by
  by_cases hP : P = 0
  · subst P
    simp
  have hp0 : 0 < p := by linarith
  let M := fun f : Ω → ℝ => ∫ ω, |f ω| ^ p ∂P
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεle (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hεlim : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hI (n : ℕ) := (integrable_rpow_sq_add_mul_derivs P p hp (ε n)
    (hεpos n) a d haL hdL 0).1
  have hIone := (integrable_rpow_sq_add_mul_derivs P p hp 1 (by norm_num) a d haL hdL 0).1
  have hlim : Filter.Tendsto (fun n => ∫ ω, (a ω ^ 2 + ε n) ^ (p / 2) ∂P)
      Filter.atTop (nhds (M a)) := by
    have ht := tendsto_integral_of_dominated_convergence (f := fun ω => |a ω| ^ p)
      (fun ω => (a ω ^ 2 + 1) ^ (p / 2))
      (fun n => (show Integrable (fun ω => (a ω ^ 2 + ε n) ^ (p / 2)) P from by
        simpa only [zero_mul, add_zero] using hI n).aestronglyMeasurable)
      (show Integrable (fun ω => (a ω ^ 2 + 1) ^ (p / 2)) P from by
        simpa only [zero_mul, add_zero] using hIone)
      (fun n => Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith [hεle n]) (by positivity))
      (Filter.Eventually.of_forall fun ω => by
        have ht := ((tendsto_const_nhds (x := a ω ^ 2)).add hεlim).rpow_const
          (p := p / 2) (Or.inr (by positivity))
        simpa only [add_zero, square_rpow] using ht)
    exact ht
  have hbelow (n : ℕ) : M (a + d) ^ (2 / p) ≤
      (∫ ω, (a ω ^ 2 + ε n) ^ (p / 2) ∂P) ^ (2 / p) +
        (p - 1) * M d ^ (2 / p) := by
    have hreg := regularized_bound P hP hm p hp (ε n) (hεpos n) a d ha haL hdL hd
    have hIad := (integrable_rpow_sq_add_mul_derivs P p hp (ε n)
      (hεpos n) a d haL hdL 1).1
    have hIad' : Integrable (fun ω => |(a + d) ω| ^ p) P := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
        (haL.add hdL).integrable_norm_rpow'
    have hmono : M (a + d) ≤ ∫ ω, ((a ω + d ω) ^ 2 + ε n) ^ (p / 2) ∂P := by
      apply integral_mono hIad' (by simpa only [one_mul] using hIad)
      intro ω
      change |(a + d) ω| ^ p ≤ ((a ω + d ω) ^ 2 + ε n) ^ (p / 2)
      rw [← square_rpow ((a + d) ω) p]
      exact Real.rpow_le_rpow (sq_nonneg _) (by simp only [Pi.add_apply]; linarith [hεpos n])
        (by positivity)
    exact (Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) hmono
      (by positivity)).trans hreg
  have hreal : M (a + d) ^ (2 / p) ≤ M a ^ (2 / p) + (p - 1) * M d ^ (2 / p) := by
    apply ge_of_tendsto ((hlim.rpow_const (p := 2 / p) (Or.inr (by positivity))).add_const
      ((p - 1) * M d ^ (2 / p)))
    exact Filter.Eventually.of_forall hbelow
  rw [norm_square_moment P p hp0 (a + d) (haL.add hdL),
    norm_square_moment P p hp0 a haL, norm_square_moment P p hp0 d hdL]
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ p - 1),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by positivity))]
  exact ENNReal.ofReal_le_ofReal hreal

end GreensCDRP

end
