-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GreensCDRP.Computations.Provider.HeatSquareIntegral

@[expose] public section

namespace GreensCDRP

theorem integral_heat_sq_mul_heat_sq_div_heat_sq :
    ∀ t : ℝ, 0 < t → ∀ x r : ℝ,
      ∫ z : ℝ, heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2 =
        Real.sqrt t / (2 * Real.sqrt (Real.pi * (t - r) * r)) *
          Set.indicator (Set.Ioo 0 t) (fun _ => 1) r :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.integral_heat_sq_mul_heat_sq_div_heat_sq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
