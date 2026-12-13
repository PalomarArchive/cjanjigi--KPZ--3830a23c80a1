-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Dynamics.Ergodic.Extreme
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsExtremePointIffMemExtremePointsOfStandardBorelSpace

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem isExtremePoint_iff_mem_extremePoints_of_standardBorelSpace {Ω : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) :
    IsExtremePoint (invariantMeasures (shiftKernel T hT)) P ↔
      (P : Measure Ω) ∈ Set.extremePoints ℝ≥0∞
        {ν : Measure Ω | MeasurePreserving T ν ν ∧ IsProbabilityMeasure ν} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.isExtremePoint_iff_mem_extremePoints_of_standardBorelSpace_provider T hT P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
