-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.InvariantMeasureExistsUniqueExtremeRepresentation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem invariantMeasure_exists_unique_extreme_representation {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) (hP : P ∈ invariantMeasures (shiftKernel T hT)) :
    ∃! μ : ProbabilityMeasure (invariantMeasures (shiftKernel T hT)),
      IsBarycentre (invariantMeasures (shiftKernel T hT)) μ P ∧
      IsConcentratedOn μ
        {R : invariantMeasures (shiftKernel T hT) |
          R.val ∈ extremePoints (invariantMeasures (shiftKernel T hT))} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.invariantMeasure_exists_unique_extreme_representation_provider hΩ T hT P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
