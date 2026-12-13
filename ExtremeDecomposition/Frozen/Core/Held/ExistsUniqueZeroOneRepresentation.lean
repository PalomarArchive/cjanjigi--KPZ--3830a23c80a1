-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Held.ZeroOneLaws
import ExtremeDecomposition.Provider.Core.Held.ExistsUniqueZeroOneRepresentation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem existsUnique_zeroOne_representation {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) :
    ∃! μ : ProbabilityMeasure (zeroOneLaws : Set (ProbabilityMeasure Ω)),
      IsBarycentre zeroOneLaws μ P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.existsUnique_zeroOne_representation_provider P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
