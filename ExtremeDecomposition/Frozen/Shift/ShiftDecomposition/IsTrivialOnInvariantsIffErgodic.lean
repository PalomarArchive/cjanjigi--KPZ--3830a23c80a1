-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Dynamics.Ergodic.Extreme
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsTrivialOn
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsTrivialOnInvariantsIffErgodic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem isTrivialOn_invariants_iff_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) (hP : P ∈ invariantMeasures (shiftKernel T hT)) :
    IsTrivialOn P (MeasurableSpace.invariants T) ↔ Ergodic T (P : Measure Ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.isTrivialOn_invariants_iff_ergodic_provider T hT P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
