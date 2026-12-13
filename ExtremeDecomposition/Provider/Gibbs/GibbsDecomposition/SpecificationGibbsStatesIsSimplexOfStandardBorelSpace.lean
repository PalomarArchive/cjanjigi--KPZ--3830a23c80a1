module

public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsSimplex
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin 1.1.B: on a standard Borel space, Gibbs states form a simplex
by Theorems 5.1 and 3.1. -/
theorem Specification.gibbsStates_isSimplex_of_standardBorelSpace_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (spec : Specification L Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    IsSimplex spec.gibbsStates := by
  -- A standard Borel space is a B-space, as in §4.2.
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply the Gibbs simplex theorem on the resulting B-space.
  exact spec.gibbsStates_isSimplex_provider hΩ hcountablyCofinal

end ExtremeDecomposition

end
