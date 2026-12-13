-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import GreensCDRP.Computations.Provider.BridgeSquareTail

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem integral_bridge_sq_over_terminal_time_interval :
    ∀ t h : ℝ, 0 < t → 0 < h → ∀ x : ℝ,
      (∀ r ∈ Set.Ioo t (t + h),
        Integrable (fun z : ℝ =>
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2)
        (Set.Ioo t (t + h)) ∧
      (∫ r in Set.Ioo t (t + h), ∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2) =
        Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
          (Real.pi / 2 - Real.arcsin (1 - 2 * h / (t + h))) ∧
      Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
          (Real.pi / 2 - Real.arcsin (1 - 2 * h / (t + h))) ≤
        4 * Real.sqrt h :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.integral_bridge_sq_over_terminal_time_interval
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
