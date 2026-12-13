-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GreensCDRP.Computations.Provider.BridgeCrossTimeKernel

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem integral_bridge_mul_bridge_at_two_end_times :
    ∀ t : ℝ, 0 < t → ∀ h : ℝ, 0 < h → ∀ x r : ℝ,
      Integrable (fun z : ℝ =>
        heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
          (heat (t - r) (x - z) * heat r z / heat t x)) ∧
      (∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) =
        Real.sqrt (t * (t + h)) /
            Real.sqrt (2 * Real.pi * r * ((t + h) * (t - r) + t * (t + h - r))) *
          Real.exp (-(x ^ 2 / (2 * t) *
            (h ^ 2 * r / ((t + h) * ((t + h) * (t - r) + t * (t + h - r)))))) *
          Set.indicator (Set.Ioo 0 t) (fun _ => 1) r :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.integral_bridge_mul_bridge_at_two_end_times
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
