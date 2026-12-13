module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GreensCDRP.Computations.Provider.BridgeIncrement

/-!
# CDRP restored version-2 provider
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory
open scoped ENNReal

universe u

/-- The CDRP bridge time-increment bounds of prop:nogap, including the unit gap
endpoint in the fixed positive gap estimate. -/
theorem integral_bridge_time_increment_sq_le_min_gap_le_one :
    ∀ T K : ℝ, 1 < T → 1 < K →
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (-K) K, ∀ h ∈ Set.Icc (0 : ℝ) 1,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)
        (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
        10 * T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ) ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, t ∈ Set.Icc δ T → t + h ∈ Set.Icc δ T →
        (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
            (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
              heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
          10 / δ ^ 3 * T ^ (3 / 2 : ℝ) * K ^ 2 * Real.sqrt h := by
  -- Reuse the accepted proof of the restored source statement.
  exact integral_bridge_time_increment_sq_le_Ioc

end GreensCDRP.Provider

end
