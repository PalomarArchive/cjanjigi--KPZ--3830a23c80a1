-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsTrivialOn
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsExtremePointInvariantMeasuresIffIsTrivialOn

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem isExtremePoint_invariantMeasures_iff_isTrivialOn {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) (hP : P ∈ invariantMeasures (shiftKernel T hT)) :
    IsExtremePoint (invariantMeasures (shiftKernel T hT)) P ↔
      IsTrivialOn P (MeasurableSpace.invariants T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.isExtremePoint_invariantMeasures_iff_isTrivialOn_provider hΩ T hT P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
