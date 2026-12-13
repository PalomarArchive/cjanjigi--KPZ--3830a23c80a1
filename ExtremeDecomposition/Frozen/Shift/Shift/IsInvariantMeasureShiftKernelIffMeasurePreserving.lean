-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
import ExtremeDecomposition.Provider.Shift.Shift.IsInvariantMeasureShiftKernelIffMeasurePreserving

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem isInvariantMeasure_shiftKernel_iff_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) (P : ProbabilityMeasure Ω) :
    IsInvariantMeasure (shiftKernel T hT) P ↔
      MeasurePreserving T (P : Measure Ω) (P : Measure Ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.isInvariantMeasure_shiftKernel_iff_measurePreserving_provider T hT P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
