module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import GreensCDRP.Computations.Provider.HeatSquareIntegral
import GreensCDRP.Analysis.ArcsinIntegral
import Mathlib.Tactic

/-!
# Integrated squared bridge density

Integrate the spatial Gaussian and then the inverse square-root time weight (`lem:int1`).
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory

/-- Integrate the spatial Gaussian and then the inverse square-root time weight (`lem:int1`). -/
theorem integral_bridge_sq :
    ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ => heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ, heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2)
        (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ, heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2) =
        Real.sqrt (t * Real.pi) / 2 := by
  intro t ht x
  let c : ℝ := Real.sqrt t / (2 * Real.sqrt Real.pi)
  -- The spatial integral leaves the inverse square-root time kernel.
  have hpoint : ∀ r ∈ Set.Ioo 0 t,
      (∫ z : ℝ, heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2) =
        c * (1 / Real.sqrt (r * (t - r))) := by
    intro r hr
    rw [GreensCDRP.Provider.integral_heat_sq_mul_heat_sq_div_heat_sq t ht x r,
      Set.indicator_of_mem hr, mul_one]
    have hsqrt : Real.sqrt (Real.pi * (t - r) * r) =
        Real.sqrt Real.pi * Real.sqrt (r * (t - r)) := by
      rw [show Real.pi * (t - r) * r = Real.pi * (r * (t - r)) by ring,
        Real.sqrt_mul Real.pi_nonneg]
    rw [hsqrt]
    dsimp [c]
    have hp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
    have hq : Real.sqrt (r * (t - r)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (mul_pos hr.1 (sub_pos.mpr hr.2)))
    field_simp [hp, hq]
  constructor
  · intro r hr
    apply Integrable.of_integral_ne_zero
    rw [GreensCDRP.Provider.integral_heat_sq_mul_heat_sq_div_heat_sq t ht x r,
      Set.indicator_of_mem hr]
    have hr0 : 0 < r := hr.1
    have htr : 0 < t - r := sub_pos.mpr hr.2
    positivity
  -- Transfer integrability and evaluate the remaining arcsine integral.
  constructor
  · have hscaled : IntegrableOn
        (fun r => c * (1 / Real.sqrt (r * (t - r)))) (Set.Ioo 0 t) := by
      exact (GreensCDRP.Analysis.arcsinKernel_integrableOn t ht).integrable.const_mul c
    have hEq : Set.EqOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2)
        (fun r => c * (1 / Real.sqrt (r * (t - r)))) (Set.Ioo 0 t) := by
      intro r hr
      exact hpoint r hr
    exact (integrableOn_congr_fun hEq measurableSet_Ioo).mpr hscaled
  · calc
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2) =
          ∫ r in Set.Ioo 0 t, c * (1 / Real.sqrt (r * (t - r))) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact hpoint r hr
      _ = c * Real.pi := by
        rw [MeasureTheory.integral_const_mul,
          GreensCDRP.Analysis.integral_arcsinKernel t ht]
      _ = Real.sqrt (t * Real.pi) / 2 := by
        dsimp [c]
        have hp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
        have hpi_div : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := by
          apply (div_eq_iff hp).2
          simpa only [pow_two] using (Real.sq_sqrt Real.pi_nonneg).symm
        calc
          (Real.sqrt t / (2 * Real.sqrt Real.pi)) * Real.pi =
              Real.sqrt t / 2 * (Real.pi / Real.sqrt Real.pi) := by
                field_simp [hp]
          _ = Real.sqrt t / 2 * Real.sqrt Real.pi := by rw [hpi_div]
          _ = Real.sqrt t * Real.sqrt Real.pi / 2 := by ring
          _ = Real.sqrt (t * Real.pi) / 2 := by rw [← Real.sqrt_mul ht.le]

end GreensCDRP.Provider

end
