-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GreensCDRP.Computations.Provider.BridgeCrossTime

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem integral_bridge_mul_bridge_time_bounds :
    ∀ δ t h T : ℝ, δ < 1 → 0 < δ → δ ≤ t → t ≤ t + h → t + h ≤ T → 1 < T → ∀ x : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x))) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x))
        (Set.Ioo 0 t) ∧
      Real.sqrt (Real.pi * t) / 2 - T / (δ * Real.sqrt Real.pi) * Real.sqrt h -
          h * (Real.sqrt Real.pi * T ^ (3 / 2 : ℝ) / (8 * δ ^ 3)) * x ^ 2 ≤
        (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) ≤
        Real.sqrt (Real.pi * t) / 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.integral_bridge_mul_bridge_time_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
