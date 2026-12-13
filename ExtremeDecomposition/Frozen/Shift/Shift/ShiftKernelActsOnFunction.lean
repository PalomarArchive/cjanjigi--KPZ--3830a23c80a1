-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
import ExtremeDecomposition.Provider.Shift.Shift.ShiftKernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem shiftKernel_actsOnFunction {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) (f : Ω → ℝ) (hf : IsBoundedMeasurable m f) :
    KernelActsOnFunction (shiftKernel T hT) f (f ∘ T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.shiftKernel_actsOnFunction_provider T hT f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
