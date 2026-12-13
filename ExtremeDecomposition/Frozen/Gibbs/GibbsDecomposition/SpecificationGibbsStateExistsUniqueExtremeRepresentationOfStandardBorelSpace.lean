-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStateExistsUniqueExtremeRepresentationOfStandardBorelSpace

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

theorem Specification.gibbsState_exists_unique_extreme_representation_of_standardBorelSpace
    {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (spec : Specification L Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (hP : IsGibbsState spec P) :
    ∃! μ : ProbabilityMeasure spec.gibbsStates,
      IsBarycentre spec.gibbsStates μ P ∧
      IsConcentratedOn μ {R : spec.gibbsStates | R.val ∈ extremePoints spec.gibbsStates} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.Specification.gibbsState_exists_unique_extreme_representation_of_standardBorelSpace_provider spec hcountablyCofinal P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
