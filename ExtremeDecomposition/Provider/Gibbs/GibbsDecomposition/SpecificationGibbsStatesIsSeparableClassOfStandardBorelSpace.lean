module

public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsSeparableClass
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Gibbs states on a standard Borel space are separable, by Dynkin §4.2 and §3.1. -/
theorem Specification.gibbsStates_isSeparableClass_of_standardBorelSpace_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (spec : Specification L Ω) :
    IsSeparableClass spec.gibbsStates := by
  -- Standard Borel spaces are B-spaces (§4.2).
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply the separating class for Gibbs states on a B-space (§3.1).
  exact spec.gibbsStates_isSeparableClass_provider hΩ

end ExtremeDecomposition

end
