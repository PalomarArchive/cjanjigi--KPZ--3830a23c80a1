-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import GreensCDRP.Computations.Provider.BridgeCrossSpace

@[expose] public section

namespace GreensCDRP

open MeasureTheory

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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.integral_bridge_mul_bridge_endpoint_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
