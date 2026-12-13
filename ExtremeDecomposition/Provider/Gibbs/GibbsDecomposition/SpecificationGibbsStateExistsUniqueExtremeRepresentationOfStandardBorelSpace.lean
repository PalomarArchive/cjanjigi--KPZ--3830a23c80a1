module

public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStateExistsUniqueExtremeRepresentation
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin 1.1.B: on a standard Borel space, each Gibbs state has a unique
representation concentrated on extreme Gibbs states, by Theorems 5.1 and 3.1. -/
theorem Specification.gibbsState_exists_unique_extreme_representation_of_standardBorelSpace_provider
    {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (spec : Specification L Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (hP : IsGibbsState spec P) :
    ∃! μ : ProbabilityMeasure spec.gibbsStates,
      IsBarycentre spec.gibbsStates μ P ∧
      IsConcentratedOn μ {R : spec.gibbsStates | R.val ∈ extremePoints spec.gibbsStates} := by
  -- Standard Borel spaces have the support system required in §4.2.
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply the representation supplied by Theorems 5.1 and 3.1.
  exact spec.gibbsState_exists_unique_extreme_representation_provider hΩ hcountablyCofinal P hP

end ExtremeDecomposition

end
