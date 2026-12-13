-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import GreensCDRP.Computations.Provider.BridgeIncrementSpace

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem integral_bridge_space_increment_sq_le :
    ∀ t : ℝ, 0 < t → ∀ x y : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          (heat (t - r) (y - z) * heat r z / heat t y -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          (heat (t - r) (y - z) * heat r z / heat t y -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)
        (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          (heat (t - r) (y - z) * heat r z / heat t y -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
        |x - y| :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.integral_bridge_space_increment_sq_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
