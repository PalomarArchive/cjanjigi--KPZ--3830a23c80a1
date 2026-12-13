module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import GaussianAnalysis.HeatKernel.ExponentialHalfLine
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Retained Gaussian half-lines

The retained half-line has the same logarithmic slope as the full Gaussian exponential moment:
the integral over the opposite half-line has Gaussian decay. This is the computation at
arXiv:2208.11255v3, lines 1302–1306.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GaussianAnalysis

theorem tendsto_log_integral_gaussianPDFReal_sub_mul_exp_halfLine_div :
    ∀ (v : ℝ≥0), v ≠ 0 → ∀ c : ℝ,
      (∀ x : ℝ,
        IntegrableOn (fun y : ℝ =>
          ProbabilityTheory.gaussianPDFReal 0 v (x - y) * Real.exp (c * y)) (Set.Ioi 0) ∧
        IntegrableOn (fun y : ℝ =>
          ProbabilityTheory.gaussianPDFReal 0 v (x - y) * Real.exp (c * y)) (Set.Iic 0) ∧
        0 < (∫ y : ℝ in Set.Ioi 0, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
          Real.exp (c * y)) ∧
        0 < (∫ y : ℝ in Set.Iic 0, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
          Real.exp (c * y))) ∧
      Tendsto (fun x : ℝ => Real.log
        (∫ y : ℝ in Set.Ioi 0, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
          Real.exp (c * y)) / x) atTop (𝓝 c) ∧
      Tendsto (fun x : ℝ => Real.log
        (∫ y : ℝ in Set.Iic 0, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
          Real.exp (c * y)) / x) atBot (𝓝 c) := by
  intro v hv c
  let g : ℝ → ℝ → ℝ := fun x y =>
    ProbabilityTheory.gaussianPDFReal 0 v (x - y) * Real.exp (c * y)
  let d : ℝ := (v : ℝ) * c ^ 2 / 2
  let R : ℝ := 2 * (v : ℝ) * (|c| + 1) + |Real.log 2| + 1
  have hv' : 0 < (v : ℝ) := by exact_mod_cast pos_of_ne_zero hv
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hg (x : ℝ) := integral_gaussianPDFReal_sub_mul_exp v hv c x
  have hgpos (x y : ℝ) : 0 < g x y := mul_pos
    (ProbabilityTheory.gaussianPDFReal_pos _ _ _ hv) (Real.exp_pos _)
  have hpos (x : ℝ) (A : Set ℝ) (hA : 0 < volume A) :
      0 < ∫ y in A, g x y := by
    have hs : Function.support (g x) = univ :=
      eq_univ_of_forall fun y => (hgpos x y).ne'
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y => (hgpos x y).le)
      (hg x).1.integrableOn, hs, univ_inter]
    exact hA
  refine ⟨fun x => ⟨(hg x).1.integrableOn, (hg x).1.integrableOn,
    hpos x _ (by simp), hpos x _ (by simp)⟩, ?_⟩
  have hsmall (x : ℝ) (hx : R ≤ |x|) :
      Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + d) ≤ Real.exp (c * x + d) / 2 := by
    have hx₁ : 2 * (v : ℝ) * (|c| + 1) ≤ |x| := by
      dsimp [R] at hx
      linarith [abs_nonneg (Real.log 2)]
    have hx₂ : Real.log 2 ≤ |x| := by
      dsimp [R] at hx
      have h : 0 ≤ 2 * (v : ℝ) * (|c| + 1) := by positivity
      linarith [le_abs_self (Real.log 2)]
    have hsquare : (|c| + 1) * |x| ≤ x ^ 2 / (2 * (v : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ = (2 * (v : ℝ) * (|c| + 1)) * |x| := by ring
        _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hx₁ (abs_nonneg x)
        _ = x ^ 2 := by rw [← pow_two, sq_abs]
    have hcx : -(c * x) ≤ |c| * |x| := by
      rw [← abs_mul]
      exact neg_le_abs _
    rw [show Real.exp (c * x + d) / 2 = Real.exp (c * x + d - Real.log 2) by
      rw [Real.exp_sub, Real.exp_log (by norm_num : 0 < (2 : ℝ))]]
    apply Real.exp_le_exp.mpr
    rw [add_mul, one_mul] at hsquare
    rw [neg_div]
    linarith
  have hlim {l : Filter ℝ} (hinv : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0))
      (hlarge : ∀ᶠ x in l, R ≤ |x|) (A : Set ℝ) (hA : MeasurableSet A)
      (hOpp : ∀ᶠ x in l, (∫ y in Aᶜ, g x y) ≤ Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + d)) :
      Tendsto (fun x : ℝ => Real.log (∫ y in A, g x y) / x) l (𝓝 c) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hbound : Tendsto (fun x : ℝ => (d + |Real.log 2|) * |x⁻¹|) l (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using (hinv.abs.const_mul (d + |Real.log 2|))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun x => dist_nonneg) ?_
    filter_upwards [hlarge, hOpp] with x hx hOppx
    have hx0 : x ≠ 0 := by
      intro he
      rw [he, abs_zero] at hx
      exact (not_le_of_gt hR) hx
    have hsum : (∫ y in A, g x y) + (∫ y in Aᶜ, g x y) = Real.exp (c * x + d) :=
      (integral_add_compl hA (hg x).1).trans (hg x).2
    have hlow : Real.exp (c * x + d) / 2 ≤ ∫ y in A, g x y := by
      linarith [hOppx.trans (hsmall x hx)]
    have hupper : (∫ y in A, g x y) ≤ Real.exp (c * x + d) :=
      (setIntegral_le_integral (hg x).1 (ae_of_all _ fun y => (hgpos x y).le)).trans_eq (hg x).2
    have hIpos : 0 < ∫ y in A, g x y := (by positivity : 0 < Real.exp (c * x + d) / 2).trans_le hlow
    have hloglow := Real.log_le_log (by positivity : 0 < Real.exp (c * x + d) / 2) hlow
    rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hloglow
    have hlogup := Real.log_le_log hIpos hupper
    rw [Real.log_exp] at hlogup
    have hdiff : |Real.log (∫ y in A, g x y) - c * x| ≤ d + |Real.log 2| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (Real.log 2), abs_nonneg (Real.log 2)]
    rw [Real.dist_eq, show Real.log (∫ y in A, g x y) / x - c =
      (Real.log (∫ y in A, g x y) - c * x) * x⁻¹ by field_simp, abs_mul]
    exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
  constructor
  · refine hlim tendsto_inv_atTop_zero ?_ (Ioi 0) measurableSet_Ioi ?_
    · filter_upwards [eventually_ge_atTop R] with x hx using hx.trans (le_abs_self x)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simpa only [g, d, compl_Ioi] using
        ((setIntegral_gaussianPDFReal_sub_mul_exp_opposite_le v hv c x).1 hx).2
  · refine hlim tendsto_inv_atBot_zero ?_ (Iic 0) measurableSet_Iic ?_
    · filter_upwards [eventually_le_atBot (-R)] with x hx
      exact (by linarith : R ≤ -x).trans (neg_le_abs x)
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      simpa only [g, d, compl_Iic] using
        ((setIntegral_gaussianPDFReal_sub_mul_exp_opposite_le v hv c x).2 hx).2

end GaussianAnalysis
end
