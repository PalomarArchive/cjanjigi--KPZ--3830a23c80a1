module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import GaussianAnalysis.HeatKernel.ExponentialHalfLine
import GaussianAnalysis.HeatKernel.RetainedHalfLine
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Gaussian convolution of a two-sided exponential

On each half-line the logarithmic slope of the convolution is the corresponding slope of the
exponential profile. The opposite half-line is controlled by the Gaussian decay estimate
from arXiv:2208.11255v3, lines 1302–1306.
-/

public section

namespace GaussianAnalysis

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

private theorem exp_neg_sq_le_exp_affine_eventually {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (c d₁ d₂ : ℝ) :
    (∀ᶠ x : ℝ in atTop, Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + d₁) ≤ Real.exp (c * x + d₂)) ∧
    (∀ᶠ x : ℝ in atBot, Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + d₁) ≤ Real.exp (c * x + d₂)) := by
  let R : ℝ := 2 * (v : ℝ) * (|c| + 1) + |d₂ - d₁| + 1
  have hlarge (x : ℝ) (hx : R ≤ |x|) :
      Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + d₁) ≤ Real.exp (c * x + d₂) := by
    have hx₁ : 2 * (v : ℝ) * (|c| + 1) ≤ |x| := by
      dsimp [R] at hx
      linarith [abs_nonneg (d₂ - d₁)]
    have hx₂ : d₁ - d₂ ≤ |x| := by
      dsimp [R] at hx
      have h : 0 ≤ 2 * (v : ℝ) * (|c| + 1) := by positivity
      linarith [neg_le_abs (d₂ - d₁)]
    have hsquare : (|c| + 1) * |x| ≤ x ^ 2 / (2 * (v : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ = (2 * (v : ℝ) * (|c| + 1)) * |x| := by ring
        _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hx₁ (abs_nonneg x)
        _ = x ^ 2 := by rw [← pow_two, sq_abs]
    have hcx : -(c * x) ≤ |c| * |x| := by rw [← abs_mul]; exact neg_le_abs _
    rw [Real.exp_le_exp, neg_div]
    rw [add_mul, one_mul] at hsquare
    linarith
  constructor
  · filter_upwards [eventually_ge_atTop R] with x hx using hlarge x (hx.trans (le_abs_self x))
  · filter_upwards [eventually_le_atBot (-R)] with x hx
    exact hlarge x ((by linarith : R ≤ -x).trans (neg_le_abs x))

theorem tendsto_log_integral_gaussianPDFReal_sub_mul_two_sided_exp_div
    (v : ℝ≥0) (hv : v ≠ 0) (lm lp : ℝ) :
    (∀ x : ℝ, Integrable (fun y : ℝ => ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
        Real.exp ((if y ≤ 0 then lm else lp) * y)) ∧
      0 < ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
        Real.exp ((if y ≤ 0 then lm else lp) * y)) ∧
    Tendsto (fun x : ℝ => Real.log (∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
      Real.exp ((if y ≤ 0 then lm else lp) * y)) / x) atTop (𝓝 lp) ∧
    Tendsto (fun x : ℝ => Real.log (∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
      Real.exp ((if y ≤ 0 then lm else lp) * y)) / x) atBot (𝓝 lm) := by
  let g (x c y : ℝ) := ProbabilityTheory.gaussianPDFReal 0 v (x - y) * Real.exp (c * y)
  let S (x y : ℝ) := ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
    Real.exp ((if y ≤ 0 then lm else lp) * y)
  let d (c : ℝ) := (v : ℝ) * c ^ 2 / 2
  let L (x : ℝ) := ∫ y in Iic (0 : ℝ), g x lm y
  let U (x : ℝ) := ∫ y in Ioi (0 : ℝ), g x lp y
  have hg (x c : ℝ) := integral_gaussianPDFReal_sub_mul_exp v hv c x
  have hg0 (x c y : ℝ) : 0 ≤ g x c y := by
    exact mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
  obtain ⟨hleft, _, hlimL⟩ := tendsto_log_integral_gaussianPDFReal_sub_mul_exp_halfLine_div v hv lm
  obtain ⟨hright, hlimU, -⟩ := tendsto_log_integral_gaussianPDFReal_sub_mul_exp_halfLine_div v hv lp
  have hsplit (x : ℝ) : S x = (Iic (0 : ℝ)).indicator (g x lm) + (Ioi (0 : ℝ)).indicator (g x lp) := by
    funext y
    by_cases hy : y ≤ 0
    · simp [S, g, hy, not_lt_of_ge hy]
    · have hy' : 0 < y := lt_of_not_ge hy
      simp [S, g, hy, hy']
  have hint (x : ℝ) : Integrable (S x) := by
    rw [hsplit]
    exact ((hleft x).2.1.integrable_indicator measurableSet_Iic).add
      ((hright x).1.integrable_indicator measurableSet_Ioi)
  have hed (x : ℝ) : (∫ y, S x y) = L x + U x := by
    rw [show (fun y => S x y) = S x from rfl, hsplit]
    have hl : Integrable ((Iic (0 : ℝ)).indicator (g x lm)) :=
      (hleft x).2.1.integrable_indicator measurableSet_Iic
    have hu : Integrable ((Ioi (0 : ℝ)).indicator (g x lp)) :=
      (hright x).1.integrable_indicator measurableSet_Ioi
    rw [integral_add' hl hu,
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi]
  have hLpos (x : ℝ) : 0 < L x := (hleft x).2.2.2
  have hUpos (x : ℝ) : 0 < U x := (hright x).2.2.1
  have hSpos (x : ℝ) : 0 < ∫ y, S x y := hed x ▸ add_pos (hLpos x) (hUpos x)
  have hfull (c : ℝ) {l : Filter ℝ} (hinv : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0))
      (hne : ∀ᶠ x : ℝ in l, x ≠ 0) :
      Tendsto (fun x : ℝ => Real.log (2 * Real.exp (c * x + d c)) / x) l (𝓝 c) := by
    have hconst : Tendsto (fun _ : ℝ => c) l (𝓝 c) := tendsto_const_nhds
    have hlim := hconst.add (hinv.const_mul (d c + Real.log 2))
    simp only [mul_zero, add_zero] at hlim
    apply hlim.congr'
    filter_upwards [hne] with x hx
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    field_simp
    ring
  refine ⟨fun x => ⟨hint x, hSpos x⟩, ?_, ?_⟩
  · have hxev := eventually_gt_atTop (0 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimU
      (hfull lp tendsto_inv_atTop_zero (hxev.mono fun _ hx => hx.ne')) ?_ ?_
    · filter_upwards [hxev] with x hx
      apply div_le_div_of_nonneg_right _ hx.le
      apply Real.log_le_log (hUpos x)
      rw [hed]
      linarith [hLpos x]
    · have hsmall := (exp_neg_sq_le_exp_affine_eventually (v := v)
        (by exact_mod_cast pos_of_ne_zero hv) lp (d lm) (d lp)).1
      filter_upwards [hxev, hsmall] with x hx hs
      apply div_le_div_of_nonneg_right _ hx.le
      apply Real.log_le_log (hSpos x)
      rw [hed]
      have hL : L x ≤ Real.exp (lp * x + d lp) :=
        (((setIntegral_gaussianPDFReal_sub_mul_exp_opposite_le v hv lm x).1 hx.le).2).trans hs
      have hU : U x ≤ Real.exp (lp * x + d lp) :=
        (setIntegral_le_integral (hg x lp).1 (ae_of_all _ (hg0 x lp))).trans_eq (hg x lp).2
      linarith
  · have hxev := eventually_lt_atBot (0 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hfull lm tendsto_inv_atBot_zero (hxev.mono fun _ hx => hx.ne)) hlimL ?_ ?_
    · have hsmall := (exp_neg_sq_le_exp_affine_eventually (v := v)
        (by exact_mod_cast pos_of_ne_zero hv) lm (d lp) (d lm)).2
      filter_upwards [hxev, hsmall] with x hx hs
      apply (div_le_div_right_of_neg hx).2
      apply Real.log_le_log (hSpos x)
      rw [hed]
      have hU : U x ≤ Real.exp (lm * x + d lm) :=
        (((setIntegral_gaussianPDFReal_sub_mul_exp_opposite_le v hv lp x).2 hx.le).2).trans hs
      have hL : L x ≤ Real.exp (lm * x + d lm) :=
        (setIntegral_le_integral (hg x lm).1 (ae_of_all _ (hg0 x lm))).trans_eq (hg x lm).2
      linarith
    · filter_upwards [hxev] with x hx
      apply (div_le_div_right_of_neg hx).2
      apply Real.log_le_log (hLpos x)
      rw [hed]
      linarith [hUpos x]

end GaussianAnalysis
end
