-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsSimplex
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.InvariantMeasuresShiftKernelIsSimplex

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem invariantMeasures_shiftKernel_isSimplex {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    IsSimplex (invariantMeasures (shiftKernel T hT)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.invariantMeasures_shiftKernel_isSimplex_provider hΩ T hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
