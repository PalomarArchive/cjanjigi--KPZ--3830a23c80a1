-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import GreensCDRP.Computations.Provider.BridgeSquareIntegral

@[expose] public section

namespace GreensCDRP

open MeasureTheory

theorem integral_bridge_sq :
    ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ => heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ, heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2)
        (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ, heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2) =
        Real.sqrt (t * Real.pi) / 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.integral_bridge_sq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
