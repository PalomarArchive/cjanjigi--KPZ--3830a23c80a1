-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsSimplex
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsSimplexOfStandardBorelSpace

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

theorem Specification.gibbsStates_isSimplex_of_standardBorelSpace {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (spec : Specification L Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    IsSimplex spec.gibbsStates :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.Specification.gibbsStates_isSimplex_of_standardBorelSpace_provider spec hcountablyCofinal
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
