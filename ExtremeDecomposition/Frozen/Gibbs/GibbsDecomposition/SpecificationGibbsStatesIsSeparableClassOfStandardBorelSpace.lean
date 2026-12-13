-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsSeparableClassOfStandardBorelSpace

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

theorem Specification.gibbsStates_isSeparableClass_of_standardBorelSpace {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (spec : Specification L Ω) :
    IsSeparableClass spec.gibbsStates :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.Specification.gibbsStates_isSeparableClass_of_standardBorelSpace_provider spec
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
