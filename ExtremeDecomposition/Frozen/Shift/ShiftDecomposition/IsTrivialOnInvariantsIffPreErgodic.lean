-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Dynamics.Ergodic.Extreme
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsTrivialOn
import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsTrivialOnInvariantsIffPreErgodic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem isTrivialOn_invariants_iff_preErgodic {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → Ω) (P : ProbabilityMeasure Ω) :
    IsTrivialOn P (MeasurableSpace.invariants T) ↔ PreErgodic T (P : Measure Ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.isTrivialOn_invariants_iff_preErgodic_provider T P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
