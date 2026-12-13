module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import GreensCDRP.Computations.Provider.HeatSquareIntegral
import GreensCDRP.Analysis.ArcsinIntegral
import Mathlib.Tactic

/-!
# Initial segment of the squared bridge density

Spatial Gaussian integration and an arcsine integral evaluate the initial time segment (`lem:int3`).
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory

/-- Spatial Gaussian integration and an arcsine integral evaluate the initial time segment
(`lem:int3`). -/
theorem integral_bridge_sq_over_initial_time_interval :
    ∀ t h : ℝ, 0 < t → 0 < h → ∀ x : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2)
        (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2) =
        Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
          (Real.arcsin (1 - 2 * h / (t + h)) + Real.pi / 2) := by
  intro t h ht hh x
  let s : ℝ := t + h
  have hs : 0 < s := by dsimp [s]; linarith
  have hts : t < s := by dsimp [s]; linarith
  let c : ℝ := Real.sqrt s / (2 * Real.sqrt Real.pi)
  -- Reduce the spatial integral to the arcsine kernel on the initial time segment.
  have hpoint : ∀ r ∈ Set.Ioo 0 t,
      (∫ z : ℝ,
        heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2) =
        c * (1 / Real.sqrt (r * (s - r))) := by
    intro r hr
    have hrs : r ∈ Set.Ioo 0 s := ⟨hr.1, lt_trans hr.2 hts⟩
    rw [GreensCDRP.Provider.integral_heat_sq_mul_heat_sq_div_heat_sq s hs x r,
      Set.indicator_of_mem hrs, mul_one]
    have hsqrt : Real.sqrt (Real.pi * (s - r) * r) =
        Real.sqrt Real.pi * Real.sqrt (r * (s - r)) := by
      rw [show Real.pi * (s - r) * r = Real.pi * (r * (s - r)) by ring,
        Real.sqrt_mul Real.pi_nonneg]
    rw [hsqrt]
    dsimp [c]
    have hp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
    have hq : Real.sqrt (r * (s - r)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (mul_pos hr.1 (sub_pos.mpr (lt_trans hr.2 hts))))
    field_simp [hp, hq]
  constructor
  · intro r hr
    apply Integrable.of_integral_ne_zero
    rw [GreensCDRP.Provider.integral_heat_sq_mul_heat_sq_div_heat_sq s hs x r,
      Set.indicator_of_mem (show r ∈ Set.Ioo 0 s from ⟨hr.1, lt_trans hr.2 hts⟩)]
    have hsr : 0 < s - r := sub_pos.mpr (lt_trans hr.2 hts)
    have hprod : 0 < Real.pi * (s - r) * r := mul_pos (mul_pos Real.pi_pos hsr) hr.1
    apply ne_of_gt
    rw [mul_one]
    exact div_pos (Real.sqrt_pos.2 hs)
      (mul_pos (by norm_num) (Real.sqrt_pos.2 hprod))
  constructor
  · have hscaled : IntegrableOn
        (fun r => c * (1 / Real.sqrt (r * (s - r)))) (Set.Ioo 0 t) := by
      exact (GreensCDRP.Analysis.arcsinKernel_integrableOn_le s t ht hts).integrable.const_mul c
    have hEq : Set.EqOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2)
        (fun r => c * (1 / Real.sqrt (r * (s - r)))) (Set.Ioo 0 t) := by
      intro r hr
      exact hpoint r hr
    exact (integrableOn_congr_fun hEq measurableSet_Ioo).mpr hscaled
  · calc
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2) =
          ∫ r in Set.Ioo 0 t, c * (1 / Real.sqrt (r * (s - r))) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact hpoint r hr
      _ = c * (Real.arcsin (2 * t / s - 1) + Real.pi / 2) := by
        rw [MeasureTheory.integral_const_mul,
          GreensCDRP.Analysis.integral_arcsinKernel_le s t ht hts]
      _ = Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
          (Real.arcsin (1 - 2 * h / (t + h)) + Real.pi / 2) := by
        dsimp [c, s]
        congr 1
        congr 1
        congr 1
        field_simp [ne_of_gt (add_pos ht hh)]
        ring

end GreensCDRP.Provider

end
