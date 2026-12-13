module

public import KPZInvariance.FourPath.TerminalRewardAux
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import KPZInvariance.Frozen.BI.K9aTerminalReward.FourPathTerminalLog
public import KPZInvariance.Frozen.BI.K9aTerminalReward.FourPathPotential

@[expose] public section

/-!
Group K9a, [BI-4.4]: the literal four-path potential `Vε`, terminal log
reward `Gε`, linear growth and spatial derivative bounds.

The covariance `Rε`, mollified interval test `j_(y,ε)` and translated slope
test are the accepted A1 objects. No K1 environment or K2 path weight is
needed for these deterministic formulas; Gaussian averaging belongs to K9b.
The Euclidean carrier agrees with P17's `SmoothFeynmanKacData (Fin 4)`.
The final result supplies its five common derivative bounds; the growth
intercept and rate are respectively zero and two. Bounds at fixed scale may
depend on the mollifier and scale, while the first partial bound is exactly four.
-/

open MeasureTheory
open scoped ContDiff NNReal

namespace KPZInvariance

/-! ### Literal definitions, [BI-4.2] and [BI-4.4] -/

example (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (y : EuclideanSpace ℝ (Fin 4)) :
    fourPathPotential φ ε y =
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
        φ.covariance ε (y i - y j) := rfl

example (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (y : EuclideanSpace ℝ (Fin 4)) :
    fourPathTerminalLog φ ε y =
      ‖∑ i : Fin 4, φ.intervalTest ε (y i)‖ ^ 2 / 2 := rfl

/-! ### [BI-4.4]: potential regularity at fixed scale -/

/-- The six covariance terms in `Vε` are nonnegative; [BI-4.2], [BI-4.4].
Together with nonnegativity of `Gε`, this supplies the partition lower bound
used by K10 and K11a. -/
theorem fourPathPotential_nonneg_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1)
    (y : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ fourPathPotential φ ε y := by
  have _hscale := hε
  -- Each of the six covariance terms is nonnegative.
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (φ.covariance_properties_provider ε).2.2.1 _

/-- The potential is smooth on the whole four-coordinate space, by the
smoothness of `Rε`; [BI-4.4], as used in [BI-4.5]. -/
theorem fourPathPotential_smooth_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) :
    ContDiff ℝ ∞ (fourPathPotential φ ε) := by
  have _hscale := hε
  -- Each covariance is smooth after the coordinate difference map.
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (φ.covariance_properties_provider ε).1.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).contDiff.sub
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j).contDiff)

/-! ### [BI-4.4]: terminal growth and derivatives -/

/-- The repaired terminal log reward is nonnegative and has the exact linear
envelope `Gε(y) ≤ 2∑ᵢ|yᵢ|`; [BI-4.4]. The constants are uniform in scale
and endpoints. -/
theorem fourPathTerminalLog_growth_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1)
    (y : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ fourPathTerminalLog φ ε y ∧
      fourPathTerminalLog φ ε y ≤ 2 * ∑ i : Fin 4, |y i| := by
  have _hscale := hε
  -- Cauchy–Schwarz bounds the squared norm of the four-test sum.
  have htri := norm_sum_le (Finset.univ : Finset (Fin 4))
    (fun i => φ.intervalTest ε (y i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    (fun _ => (1 : ℝ)) (fun i => ‖φ.intervalTest ε (y i)‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  norm_num only [Nat.cast_ofNat] at hcs
  have htests : (∑ i : Fin 4, ‖φ.intervalTest ε (y i)‖ ^ 2) ≤
      ∑ i : Fin 4, |y i| :=
    Finset.sum_le_sum fun i _ => (φ.intervalTest_properties_provider ε).2.2.1 _
  have hsquare : ‖∑ i : Fin 4, φ.intervalTest ε (y i)‖ ^ 2 ≤
      (∑ i : Fin 4, ‖φ.intervalTest ε (y i)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  unfold fourPathTerminalLog
  exact ⟨div_nonneg (sq_nonneg _) (by norm_num), by linarith only [hsquare, hcs, htests]⟩

/-- Smoothness of the mollified interval tests gives smoothness of `Gε`;
[BI-4.4]. In particular the terminal log reward satisfies P17's spatial
regularity requirement. -/
theorem fourPathTerminalLog_smooth_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) :
    ContDiff ℝ ∞ (fourPathTerminalLog φ ε) := by
  have _hscale := hε
  -- Smoothness passes through the sum and squared Hilbert norm.
  exact ((ContDiff.sum fun i _ => (φ.intervalTest_properties_provider ε).1.comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).contDiff).norm_sq ℝ).div_const 2

/-- The first partial of `Gε` is the sum of four slope–interval contractions;
[BI-4.4]. These are exactly A1's contractions with the oriented covariance
integral, including negative endpoints. -/
theorem fourPathTerminalLog_fderiv_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1)
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    fderiv ℝ (fourPathTerminalLog φ ε) y
        (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      ∑ j : Fin 4, inner ℝ (φ.slopeTest ε (y i)) (φ.intervalTest ε (y j)) := by
  have _hscale := hε
  -- Differentiate the four interval tests, then their half squared norm.
  let p (j : Fin 4) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j
  have hd := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin 4)))
    (fun j _ => ((φ.intervalTest_properties_provider ε).2.1 (y j)).hasFDerivAt.comp y
      (p j).hasFDerivAt)
  have hg := hd.norm_sq.const_smul (1 / 2 : ℝ)
  have hfun : fourPathTerminalLog φ ε =
      (1 / 2 : ℝ) • (fun x => ‖(∑ j : Fin 4, φ.intervalTest ε ∘ (p j)) x‖ ^ 2) := by
    ext x
    simp [fourPathTerminalLog, p, div_eq_mul_inv, mul_comm]
  rw [hfun, hg.fderiv]
  simp [ContinuousLinearMap.comp_apply, p, EuclideanSpace.basisFun_apply,
    PiLp.proj_apply, real_inner_comm]

/-- Each of the four contractions has absolute value at most one, giving
the uniform first partial bound `|∂ᵢGε| ≤ 4`; [BI-4.4]. This is the bound
needed for the free heat term down to remaining time zero in K11a. -/
theorem fourPathTerminalLog_partial_bound_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1)
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    |fderiv ℝ (fourPathTerminalLog φ ε) y
      (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤ 4 := by
  -- Each slope–interval contraction is bounded by one.
  rw [fourPathTerminalLog_fderiv_provider φ ε hε]
  calc
    |∑ j : Fin 4, inner ℝ (φ.slopeTest ε (y i)) (φ.intervalTest ε (y j))| ≤
        ∑ j : Fin 4, |inner ℝ (φ.slopeTest ε (y i)) (φ.intervalTest ε (y j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
      (φ.slope_interval_contraction_provider ε (y i) (y j)).2.2.2
    _ = 4 := by norm_num

open TerminalRewardAux

private theorem potential_bound (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ y : EuclideanSpace ℝ (Fin 4),
      ‖iteratedFDeriv ℝ n (fourPathPotential φ ε) y‖ ≤ C := by
  classical
  let p (i : Fin 4) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i
  have hs (i j : Fin 4) : ContDiff ℝ ∞ (φ.covariance ε ∘ (p i - p j)) :=
    (φ.covariance_properties_provider ε).1.comp (p i - p j).contDiff
  apply bound_sum
  · intro i _
    exact ContDiff.sum (fun j _ => hs i j)
  · intro i _
    apply bound_sum
    · intro j _
      exact hs i j
    · intro j _
      exact bound_comp_linear (φ.covariance_properties_provider ε).1
        (p i - p j) n (covariance_bound φ ε n)

private theorem terminal_fderiv_eq (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) :
    fderiv ℝ (fourPathTerminalLog φ ε) = fun y =>
      ∑ i : Fin 4, ∑ j : Fin 4,
        (φ.covariancePrimitive ε (y i) + φ.covariancePrimitive ε (y j - y i)) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i := by
  funext y
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext
  intro k
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
  rw [fourPathTerminalLog_fderiv_provider φ ε hε]
  simp only [sum_apply,
    smul_apply, PiLp.proj_apply, EuclideanSpace.basisFun_apply]
  simp
  exact Finset.sum_congr rfl (fun j _ =>
    (φ.slope_interval_contraction_provider ε (y k) (y j)).2.2.1)

private theorem terminal_fderiv_bound (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ y : EuclideanSpace ℝ (Fin 4),
      ‖iteratedFDeriv ℝ n (fderiv ℝ (fourPathTerminalLog φ ε)) y‖ ≤ C := by
  let p (i : Fin 4) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i
  let r := φ.covariancePrimitive ε
  have hr : ContDiff ℝ ∞ r := (φ.covariancePrimitive_properties_provider ε).2.1
  have hs (i j : Fin 4) : ContDiff ℝ ∞ (fun y => r (p i y) + r ((p j - p i) y)) :=
    (hr.comp (p i).contDiff).add (hr.comp (p j - p i).contDiff)
  have hb (i j : Fin 4) : ∃ C : ℝ≥0, ∀ y,
      ‖iteratedFDeriv ℝ n (fun y => r (p i y) + r ((p j - p i) y)) y‖ ≤ C :=
    bound_add (hr.comp (p i).contDiff) (hr.comp (p j - p i).contDiff) n
      (bound_comp_linear hr (p i) n (primitive_bound φ ε n))
      (bound_comp_linear hr (p j - p i) n (primitive_bound φ ε n))
  rw [terminal_fderiv_eq φ ε hε]
  apply bound_sum
  · intro i _
    apply ContDiff.sum
    intro j _
    exact (hs i j).smul contDiff_const
  · intro i _
    apply bound_sum
    · intro j _
      exact (hs i j).smul contDiff_const
    · intro j _
      exact bound_linear_comp (hs i j) (ContinuousLinearMap.toSpanSingleton ℝ (p i))
        n (hb i j)

/-- Every positive-order spatial derivative of `Gε` is bounded at fixed
scale; [BI-4.4]. The bound is chosen after the mollifier, scale and derivative
order, and before the endpoints. Order zero is excluded because `Gε` grows. -/
theorem fourPathTerminalLog_bounded_derivatives_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ y : EuclideanSpace ℝ (Fin 4),
      ‖iteratedFDeriv ℝ n (fourPathTerminalLog φ ε) y‖ ≤ C := by
  -- Positive-order derivatives are derivatives of the explicit gradient.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨C, hC⟩ := terminal_fderiv_bound φ ε hε m
  exact ⟨C, fun y => by
    rw [← norm_iteratedFDeriv_fderiv]
    exact hC y⟩

/-! ### [BI-4.4]: bounds in the form consumed by P17 and P19 -/

/-- At fixed scale the potential and its first two derivatives, and the
first two derivatives of `Gε`, have one common finite bound; [BI-4.4], used
in [BI-4.5]. These are precisely the five norm bounds in P17's smooth
Feynman–Kac data, with no boundedness requirement on `exp(Gε)` or on `Gε`.
K10 and K11a combine this with smoothness and the linear growth estimate. -/
theorem fourPath_fixed_scale_bounds_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) :
    ∃ C : ℝ≥0, ∀ y : EuclideanSpace ℝ (Fin 4),
      |fourPathPotential φ ε y| ≤ C ∧
      ‖fderiv ℝ (fourPathPotential φ ε) y‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fourPathPotential φ ε)) y‖ ≤ C ∧
      ‖fderiv ℝ (fourPathTerminalLog φ ε) y‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fourPathTerminalLog φ ε)) y‖ ≤ C := by
  -- Bound the five derivatives separately, then add their bounds.
  obtain ⟨C₀, h₀⟩ := potential_bound φ ε 0
  obtain ⟨C₁, h₁⟩ := potential_bound φ ε 1
  obtain ⟨C₂, h₂⟩ := potential_bound φ ε 2
  obtain ⟨D₁, hd₁⟩ := terminal_fderiv_bound φ ε hε 0
  obtain ⟨D₂, hd₂⟩ := terminal_fderiv_bound φ ε hε 1
  refine ⟨C₀ + C₁ + C₂ + D₁ + D₂, fun y => ?_⟩
  have hv₀ := h₀ y
  have hv₁ := h₁ y
  have hv₂ := h₂ y
  have hg₁ := hd₁ y
  have hg₂ := hd₂ y
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hv₀
  rw [norm_iteratedFDeriv_one] at hv₁
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at hv₂
  rw [norm_iteratedFDeriv_zero] at hg₁
  rw [norm_iteratedFDeriv_one] at hg₂
  simp only [NNReal.coe_add]
  exact ⟨hv₀.trans (by linarith only [NNReal.coe_nonneg C₀, NNReal.coe_nonneg C₁, NNReal.coe_nonneg C₂, NNReal.coe_nonneg D₁, NNReal.coe_nonneg D₂]), hv₁.trans (by linarith only [NNReal.coe_nonneg C₀, NNReal.coe_nonneg C₁, NNReal.coe_nonneg C₂, NNReal.coe_nonneg D₁, NNReal.coe_nonneg D₂]),
    hv₂.trans (by linarith only [NNReal.coe_nonneg C₀, NNReal.coe_nonneg C₁, NNReal.coe_nonneg C₂, NNReal.coe_nonneg D₁, NNReal.coe_nonneg D₂]), hg₁.trans (by linarith only [NNReal.coe_nonneg C₀, NNReal.coe_nonneg C₁, NNReal.coe_nonneg C₂, NNReal.coe_nonneg D₁, NNReal.coe_nonneg D₂]), hg₂.trans (by linarith only [NNReal.coe_nonneg C₀, NNReal.coe_nonneg C₁, NNReal.coe_nonneg C₂, NNReal.coe_nonneg D₁, NNReal.coe_nonneg D₂])⟩

end KPZInvariance
