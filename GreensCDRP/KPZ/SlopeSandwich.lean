module

public import GreensCDRP.Frozen.Assumptions.AsymptoticSlopeClass
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import GreensCDRP.KPZ.AsymptoticSlopeData
import GaussianAnalysis.HeatKernel.AsymmetricExponential
import GaussianAnalysis.HeatKernel.ExponentialQuartic
import GaussianAnalysis.HeatKernel.SlopeComparison
import Mathlib.Tactic

/-!
# Deterministic slope conservation under the Green-kernel bounds

The upper Green weight and its reciprocal lower weight turn the two-sided affine bounds
on the height into an exponential sandwich. The density is `exp f` (L17). The lower
sandwich retains the factor `exp (-ε * |x|)` in the observation coordinate. This is the
comparison at arXiv:2208.11255v3, lines 1290–1307.
-/

public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

private theorem scaled_gaussian_profile_lintegral (v : ℝ≥0) (x lm lp d : ℝ) (hd : 0 ≤ d)
    (hI : Integrable (fun y : ℝ => gaussianPDFReal 0 v (x - y) *
      Real.exp ((if y ≤ 0 then lm else lp) * y))) :
    (∫⁻ y : ℝ, ENNReal.ofReal (d *
        (gaussianPDFReal 0 v (x - y) * Real.exp ((if y ≤ 0 then lm else lp) * y)))) =
      ENNReal.ofReal (d * ∫ y : ℝ, gaussianPDFReal 0 v (x - y) *
        Real.exp ((if y ≤ 0 then lm else lp) * y)) := by
  have hm : AEMeasurable (fun y : ℝ => ENNReal.ofReal (gaussianPDFReal 0 v (x - y) *
      Real.exp ((if y ≤ 0 then lm else lp) * y))) volume := hI.aemeasurable.ennreal_ofReal
  rw [ENNReal.ofReal_mul hd]
  simp_rw [ENNReal.ofReal_mul hd]
  rw [lintegral_const_mul'' _ hm, ← ofReal_integral_eq_lintegral_ofReal hI]
  exact ae_of_all _ fun y => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le

private theorem weighted_exp_two_sided_bounds {f : ℝ → ℝ} {lm lp : ℝ} (hf : f ∈ asymptoticSlopeClass lm lp)
    {k : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hk : ∀ x y : ℝ,
      C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ k x y ∧
      k x y ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ x y : ℝ,
      (M⁻¹ * Real.exp (-ε * |x|)) * Real.exp ((if y ≤ 0 then lm + 2 * ε else lp - 2 * ε) * y)
          ≤ k x y * Real.exp (f y) ∧
      k x y * Real.exp (f y) ≤
        (M * Real.exp (ε * |x|)) * Real.exp ((if y ≤ 0 then lm - 2 * ε else lp + 2 * ε) * y) := by
  obtain ⟨A, _, hA⟩ := hoa_abs_sub_slope_le hf ε hε
  obtain ⟨D, hD, hDbd⟩ := GaussianAnalysis.exists_quartic_le_exp_abs_mul hε
  refine ⟨C * D * Real.exp A, by positivity, fun x y => ?_⟩
  let P : ℝ := 1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)
  let l : ℝ := if y ≤ 0 then lm + 2 * ε else lp - 2 * ε
  let u : ℝ := if y ≤ 0 then lm - 2 * ε else lp + 2 * ε
  have hP : 0 < P := by dsimp [P]; positivity
  have hb : P ≤ D * Real.exp (ε * |x|) * Real.exp (ε * |y|) := hDbd x y
  have hrec : D⁻¹ * Real.exp (-ε * |x|) * Real.exp (-ε * |y|) ≤ P⁻¹ := by
    simp only [neg_mul, Real.exp_neg, ← mul_inv]
    exact inv_anti₀ hP hb
  have hfh := abs_le.mp (hA y)
  have hslopes : l * y - A ≤ -ε * |y| + f y ∧ ε * |y| + f y ≤ A + u * y := by
    by_cases hy : y ≤ 0
    · dsimp [l, u]
      rw [ite_eq_left hy, ite_eq_left hy, abs_of_nonpos hy]
      rw [ite_eq_left hy, abs_of_nonpos hy] at hfh
      constructor <;> nlinarith only [hfh.1, hfh.2]
    · have hy' : 0 ≤ y := (lt_of_not_ge hy).le
      dsimp [l, u]
      rw [ite_eq_right hy, ite_eq_right hy, abs_of_nonneg hy']
      rw [ite_eq_right hy, abs_of_nonneg hy'] at hfh
      constructor <;> nlinarith only [hfh.1, hfh.2]
  have heL := Real.exp_le_exp.mpr hslopes.1
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_add] at heL
  have heU := Real.exp_le_exp.mpr hslopes.2
  rw [Real.exp_add, Real.exp_add] at heU
  constructor
  · calc
      _ = (C⁻¹ * (D⁻¹ * Real.exp (-ε * |x|))) * (Real.exp (l * y) * (Real.exp A)⁻¹) := by
          rw [mul_inv, mul_inv]
          ring
      _ ≤ (C⁻¹ * (D⁻¹ * Real.exp (-ε * |x|))) * (Real.exp (-ε * |y|) * Real.exp (f y)) :=
        mul_le_mul_of_nonneg_left heL (by positivity)
      _ = (C⁻¹ * (D⁻¹ * Real.exp (-ε * |x|) * Real.exp (-ε * |y|))) * Real.exp (f y) := by ring
      _ ≤ (C⁻¹ * P⁻¹) * Real.exp (f y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrec (by positivity)) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (hk x y).1 (Real.exp_pos _).le
  · calc
      _ ≤ C * P * Real.exp (f y) := mul_le_mul_of_nonneg_right (hk x y).2 (Real.exp_pos _).le
      _ ≤ C * (D * Real.exp (ε * |x|) * Real.exp (ε * |y|)) * Real.exp (f y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le) (Real.exp_pos _).le
      _ = (C * D * Real.exp (ε * |x|)) * (Real.exp (ε * |y|) * Real.exp (f y)) := by ring
      _ ≤ (C * D * Real.exp (ε * |x|)) * (Real.exp A * Real.exp (u * y)) :=
        mul_le_mul_of_nonneg_left heU (by positivity)
      _ = _ := by ring

/-- The two limits of the log readout under the printed forward or backward kernel bounds. -/
theorem tendsto_log_lintegral_gaussian_weighted_slopes
    (v : ℝ≥0) (hv : v ≠ 0) (lm lp : ℝ) (f : ℝ → ℝ) (hf : f ∈ asymptoticSlopeClass lm lp)
    (k : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 < C)
    (hk : ∀ x y : ℝ,
      C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ k x y ∧
      k x y ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    (hfin : ∀ x : ℝ, 0 < (∫⁻ y : ℝ, ENNReal.ofReal (gaussianPDFReal 0 v (x - y) *
      k x y * Real.exp (f y))) ∧
      (∫⁻ y : ℝ, ENNReal.ofReal (gaussianPDFReal 0 v (x - y) * k x y * Real.exp (f y))) < ∞) :
    Tendsto (fun x => Real.log ((∫⁻ y : ℝ, ENNReal.ofReal (gaussianPDFReal 0 v (x - y) *
      k x y * Real.exp (f y))).toReal) / x) atBot (𝓝 lm) ∧
    Tendsto (fun x => Real.log ((∫⁻ y : ℝ, ENNReal.ofReal (gaussianPDFReal 0 v (x - y) *
      k x y * Real.exp (f y))).toReal) / x) atTop (𝓝 lp) := by
  let J (x : ℝ) := ∫⁻ y : ℝ, ENNReal.ofReal (gaussianPDFReal 0 v (x - y) * k x y * Real.exp (f y))
  have hJ (x : ℝ) : 0 < (J x).toReal :=
    ENNReal.toReal_pos (hfin x).1.ne' (hfin x).2.ne
  apply GaussianAnalysis.tendsto_log_div_of_two_sided_gaussian_bounds v hv lm lp
    (fun x => (J x).toReal) hJ
  intro ε hε
  obtain ⟨M, hM, hMbd⟩ := weighted_exp_two_sided_bounds hf hC hk hε
  refine ⟨M, hM, fun x => ?_⟩
  let dL := M⁻¹ * Real.exp (-ε * |x|)
  let dU := M * Real.exp (ε * |x|)
  have hdL : 0 ≤ dL := by dsimp [dL]; positivity
  have hdU : 0 ≤ dU := by dsimp [dU]; positivity
  let L := ∫ y : ℝ, gaussianPDFReal 0 v (x - y) *
    Real.exp ((if y ≤ 0 then lm + 2 * ε else lp - 2 * ε) * y)
  let U := ∫ y : ℝ, gaussianPDFReal 0 v (x - y) *
    Real.exp ((if y ≤ 0 then lm - 2 * ε else lp + 2 * ε) * y)
  have hL := (GaussianAnalysis.tendsto_log_integral_gaussianPDFReal_sub_mul_two_sided_exp_div
    v hv (lm + 2 * ε) (lp - 2 * ε)).1 x
  have hU := (GaussianAnalysis.tendsto_log_integral_gaussianPDFReal_sub_mul_two_sided_exp_div
    v hv (lm - 2 * ε) (lp + 2 * ε)).1 x
  have hL0 : 0 ≤ L := hL.2.le
  have hU0 : 0 ≤ U := hU.2.le
  change dL * L ≤ (J x).toReal ∧ (J x).toReal ≤ dU * U
  have hlow : ENNReal.ofReal (dL * L) ≤ J x := by
    rw [← scaled_gaussian_profile_lintegral v x _ _ dL hdL hL.1]
    apply lintegral_mono
    intro y
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show dL * (gaussianPDFReal 0 v (x - y) *
      Real.exp ((if y ≤ 0 then lm + 2 * ε else lp - 2 * ε) * y)) =
      gaussianPDFReal 0 v (x - y) *
        (dL * Real.exp ((if y ≤ 0 then lm + 2 * ε else lp - 2 * ε) * y)) by ring,
      mul_assoc (gaussianPDFReal 0 v (x - y)) (k x y) (Real.exp (f y))]
    exact mul_le_mul_of_nonneg_left (hMbd x y).1 (gaussianPDFReal_nonneg _ _ _)
  have hupp : J x ≤ ENNReal.ofReal (dU * U) := by
    rw [← scaled_gaussian_profile_lintegral v x _ _ dU hdU hU.1]
    apply lintegral_mono
    intro y
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show dU * (gaussianPDFReal 0 v (x - y) *
      Real.exp ((if y ≤ 0 then lm - 2 * ε else lp + 2 * ε) * y)) =
      gaussianPDFReal 0 v (x - y) *
        (dU * Real.exp ((if y ≤ 0 then lm - 2 * ε else lp + 2 * ε) * y)) by ring,
      mul_assoc (gaussianPDFReal 0 v (x - y)) (k x y) (Real.exp (f y))]
    exact mul_le_mul_of_nonneg_left (hMbd x y).2 (gaussianPDFReal_nonneg _ _ _)
  constructor
  · simpa only [ENNReal.toReal_ofReal (mul_nonneg hdL hL0)] using
      ENNReal.toReal_mono (hfin x).2.ne hlow
  · simpa only [ENNReal.toReal_ofReal (mul_nonneg hdU hU0)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hupp

end GreensCDRP
end
