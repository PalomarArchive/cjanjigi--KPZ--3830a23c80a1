-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import GreensCDRP.Computations.Provider.BridgeSquareHead

@[expose] public section

namespace GreensCDRP

open MeasureTheory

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
          (Real.arcsin (1 - 2 * h / (t + h)) + Real.pi / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.integral_bridge_sq_over_initial_time_interval
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
