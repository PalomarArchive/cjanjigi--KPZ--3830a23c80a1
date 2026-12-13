module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.Analysis.ArcsinIntegral
import GreensCDRP.Computations.BridgeSpaceParameterIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-! Spatial Gaussian integration and the parameter estimate of `lem:xybd`. -/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory Set Filter
open scoped Topology

private lemma cross_space (t x y r : ℝ) (ht : 0 < t)
    (hrmem : r ∈ Set.Ioo 0 t) :
    Integrable (fun z : ℝ => heat (t-r) (y-z) * heat r z / heat t y *
      (heat (t-r) (x-z) * heat r z / heat t x)) ∧
    (∫ z : ℝ, heat (t-r) (y-z) * heat r z / heat t y *
      (heat (t-r) (x-z) * heat r z / heat t x)) =
      (Real.sqrt t / (2 * Real.sqrt Real.pi) * (1 / Real.sqrt (r*(t-r)))) *
        Real.exp (-((x-y)^2*r/(4*t*(t-r)))) := by
  have hr : 0 < r := hrmem.1
  have htr : 0 < t-r := sub_pos.mpr hrmem.2
  -- Localize the square-completion constants to positive times and 0 < r < t.
  let crossA : ℝ := t / (r * (t-r))
  let crossM : ℝ := r * (x+y) / (2*t)
  let crossE : ℝ := -((x-y)^2*r/(4*t*(t-r)))
  let crossK : ℝ := ((Real.sqrt (2*Real.pi*(t-r)))⁻¹ *
    (Real.sqrt (2*Real.pi*r))⁻¹ / (Real.sqrt (2*Real.pi*t))⁻¹)^2
  let crossW : ℝ := Real.sqrt t / (2 * Real.sqrt Real.pi) *
    (1 / Real.sqrt (r*(t-r)))
  -- Complete the square in the spatial variable.
  have hgaussian : ∀ z : ℝ,
      heat (t-r) (y-z) * heat r z / heat t y *
        (heat (t-r) (x-z) * heat r z / heat t x) =
      crossK * Real.exp crossE * Real.exp (-crossA * (z-crossM)^2) := by
    intro z
    have hexp : -(y-z)^2/(2*(t-r)) - z^2/(2*r) + y^2/(2*t) -
        (x-z)^2/(2*(t-r)) - z^2/(2*r) + x^2/(2*t) =
        crossE - crossA * (z-crossM)^2 := by
      dsimp [crossE, crossA, crossM]
      field_simp [ne_of_gt ht, ne_of_gt hr, ne_of_gt htr]
      ring
    rw [HeatKernel.heat_eq_of_pos htr _, HeatKernel.heat_eq_of_pos hr _,
      HeatKernel.heat_eq_of_pos ht _, HeatKernel.heat_eq_of_pos ht _, HeatKernel.heat_eq_of_pos htr _]
    let a := Real.sqrt (2 * Real.pi * (t-r))
    let b := Real.sqrt (2 * Real.pi * r)
    let c := Real.sqrt (2 * Real.pi * t)
    let ey := Real.exp (-(y-z)^2/(2*(t-r)))
    let ex := Real.exp (-(x-z)^2/(2*(t-r)))
    let er := Real.exp (-z^2/(2*r))
    let eY := Real.exp (-y^2/(2*t))
    let eX := Real.exp (-x^2/(2*t))
    have hsplit :
        ((a⁻¹ * ey) * (b⁻¹ * er) / (c⁻¹ * eY)) *
          ((a⁻¹ * ex) * (b⁻¹ * er) / (c⁻¹ * eX)) =
        crossK * ((ey * er / eY) * (ex * er / eX)) := by
      dsimp [crossK, a, b, c, ey, ex, er, eY, eX]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    rw [hsplit]
    dsimp [ey, ex, er, eY, eX]
    have hratio :
        Real.exp (-(y-z)^2/(2*(t-r))) * Real.exp (-z^2/(2*r)) /
          Real.exp (-y^2/(2*t)) *
          (Real.exp (-(x-z)^2/(2*(t-r))) * Real.exp (-z^2/(2*r)) /
            Real.exp (-x^2/(2*t))) =
        Real.exp crossE * Real.exp (-crossA * (z-crossM)^2) := by
      simp only [div_eq_mul_inv, ← Real.exp_neg]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      convert hexp using 1 <;> ring
    rw [hratio]
    ring
  -- Evaluate the Gaussian coefficient after translation.
  have hconstant : crossK * Real.sqrt (Real.pi / crossA) = crossW := by
    have hA : 0 < crossA := by dsimp [crossA]; positivity
    have hK : 0 < crossK := by dsimp [crossK]; positivity
    apply (sq_eq_sq₀ (by positivity : 0 ≤ crossK * Real.sqrt (Real.pi / crossA))
      (by dsimp [crossW]; positivity : 0 ≤ crossW)).1
    have hp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
    have hT : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hR : Real.sqrt (r * (t-r)) ^ 2 = r * (t-r) := Real.sq_sqrt (by positivity)
    have hP : Real.sqrt (2*Real.pi*(t-r)) ^ 2 = 2*Real.pi*(t-r) := Real.sq_sqrt (by positivity)
    have hQ : Real.sqrt (2*Real.pi*r) ^ 2 = 2*Real.pi*r := Real.sq_sqrt (by positivity)
    have hS : Real.sqrt (2*Real.pi*t) ^ 2 = 2*Real.pi*t := Real.sq_sqrt (by positivity)
    have hG : Real.sqrt (Real.pi / crossA)^2 = Real.pi / crossA := Real.sq_sqrt (by positivity)
    simp only [mul_pow, hG]
    dsimp [crossK, crossA, crossW]
    simp only [mul_pow, div_pow, inv_pow, hp, hT, hR, hP, hQ, hS]
    field_simp [ne_of_gt ht, ne_of_gt hr, ne_of_gt htr, Real.pi_ne_zero]
  -- Integrate the translated Gaussian, retaining spatial integrability.
  have hA : 0 < crossA := by dsimp [crossA]; positivity
  have hg : Integrable (fun z : ℝ => Real.exp (-crossA * (z-crossM)^2)) := by
    have hc := (measurePreserving_add_right volume (-crossM)).integrable_comp
      (g := fun z : ℝ => Real.exp (-crossA * z^2)) (by fun_prop)
    simpa [Function.comp_def, sub_eq_add_neg] using hc.mpr (integrable_exp_neg_mul_sq hA)
  have heq : (fun z : ℝ => heat (t-r) (y-z) * heat r z / heat t y *
      (heat (t-r) (x-z) * heat r z / heat t x)) =
      fun z => crossK * Real.exp crossE *
        Real.exp (-crossA * (z-crossM)^2) := by
    funext z
    exact hgaussian z
  rw [heq]
  constructor
  · exact hg.const_mul _
  · rw [integral_const_mul, integral_sub_right_eq_self
      (fun z : ℝ => Real.exp (-crossA * z^2)) crossM, integral_gaussian]
    calc
      _ = (crossK * Real.sqrt (Real.pi / crossA)) * Real.exp crossE := by ring
      _ = _ := by rw [hconstant]

/-- CDRP bridge cross-term bounds from `lem:xybd`, with spatial and temporal integrability. -/
theorem integral_bridge_mul_bridge_endpoint_bounds :
    ∀ t : ℝ, 0 < t → ∀ x y : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          heat (t - r) (y - z) * heat r z / heat t y *
            (heat (t - r) (x - z) * heat r z / heat t x))) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t - r) (y - z) * heat r z / heat t y *
            (heat (t - r) (x - z) * heat r z / heat t x))
        (Set.Ioo 0 t) ∧
      Real.sqrt (Real.pi * t) / 2 - |x - y| / 2 ≤
        (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t - r) (y - z) * heat r z / heat t y *
            (heat (t - r) (x - z) * heat r z / heat t x)) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t - r) (y - z) * heat r z / heat t y *
            (heat (t - r) (x - z) * heat r z / heat t x)) ≤
        Real.sqrt (Real.pi * t) / 2 :=
  by
    intro t ht x y
    -- The Gaussian calculation gives the time integrand on its valid interval.
    let W : ℝ → ℝ := fun r => Real.sqrt t / (2 * Real.sqrt Real.pi) *
      (1 / Real.sqrt (r * (t-r)))
    let E : ℝ → ℝ := fun r => -((x-y)^2*r/(4*t*(t-r)))
    let F : ℝ → ℝ := fun r => ∫ z : ℝ,
      heat (t-r) (y-z) * heat r z / heat t y *
        (heat (t-r) (x-z) * heat r z / heat t x)
    have hpoint : Set.EqOn F (fun r => W r * Real.exp (E r)) (Set.Ioo 0 t) :=
      fun r hr => (cross_space t x y r ht hr).2
    have hWi : IntegrableOn W (Set.Ioo 0 t) :=
      (GreensCDRP.Analysis.arcsinKernel_integrableOn t ht).const_mul _
    have hWI : (∫ r in Set.Ioo 0 t, W r) = Real.sqrt (Real.pi*t)/2 := by
      simpa only [neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one] using
        (BridgeSpaceParameterIntegral.substitution t ht 0 (le_refl 0)).2.trans
          (BridgeSpaceParameterIntegral.I_zero t ht)
    have hbound : ∀ r ∈ Set.Ioo 0 t,
        0 ≤ W r * Real.exp (E r) ∧
        W r * Real.exp (E r) ≤ W r := by
      intro r hr
      have hw : 0 ≤ W r := by dsimp [W]; positivity
      constructor
      · positivity
      · apply mul_le_of_le_one_right hw
        apply Real.exp_le_one_iff.mpr
        dsimp [E]
        have htr : 0 < t-r := sub_pos.mpr hr.2
        apply neg_nonpos.mpr
        have hr0 : 0 < r := hr.1
        positivity
    have hmeas : AEStronglyMeasurable
        (fun r => W r * Real.exp (E r)) (volume.restrict (Set.Ioo 0 t)) := by
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
      intro r hr
      have hrpos : 0 < r := hr.1
      have htrpos : 0 < t-r := sub_pos.mpr hr.2
      have hsqrt : Real.sqrt (r * (t-r)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hrpos htrpos))
      dsimp [W, E]
      fun_prop (disch := first | assumption | positivity)
    have hscaled : IntegrableOn
        (fun r => W r * Real.exp (E r)) (Set.Ioo 0 t) := by
      apply hWi.mono' hmeas
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (hbound r hr).1]
      exact (hbound r hr).2
    have hint : IntegrableOn F (Set.Ioo 0 t) :=
      (integrableOn_congr_fun hpoint measurableSet_Ioo).mpr hscaled
    have hupper : (∫ r in Set.Ioo 0 t, F r) ≤ Real.sqrt (Real.pi*t)/2 := by
      rw [← hWI]
      apply integral_mono_ae hint hWi
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [hpoint hr]
      exact (hbound r hr).2
    refine ⟨fun r hr => (cross_space t x y r ht hr).1, hint, ?_, hupper⟩
    -- Substitute the source parameter and integrate its derivative estimate.
    have hα : 0 ≤ (x-y)^2/4 := by positivity
    have hI : (∫ r in Set.Ioo 0 t, F r) =
        BridgeSpaceParameterIntegral.I t ht ((x-y)^2/4) hα := by
      rw [← (BridgeSpaceParameterIntegral.substitution t ht ((x-y)^2/4) hα).2]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      rw [hpoint hr]
      dsimp [W, E]
      congr 2
      field_simp
    have hsqrt : Real.sqrt ((x-y)^2/4) = |x-y|/2 := by
      rw [Real.sqrt_div (sq_nonneg (x-y)), Real.sqrt_sq_eq_abs]
      norm_num
    change Real.sqrt (Real.pi*t)/2 - |x-y|/2 ≤ ∫ r in Set.Ioo 0 t, F r
    rw [hI, ← hsqrt]
    exact BridgeSpaceParameterIntegral.lower_bound t ht ((x-y)^2/4) hα

end GreensCDRP.Provider
end
