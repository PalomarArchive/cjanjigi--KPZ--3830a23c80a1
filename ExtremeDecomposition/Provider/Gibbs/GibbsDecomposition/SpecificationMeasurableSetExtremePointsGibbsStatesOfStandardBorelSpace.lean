module

public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationMeasurableSetExtremePointsGibbsStates
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- The extreme Gibbs states on a standard Borel space form a measurable trace class,
by Dynkin Theorems 5.1 and 3.1 and §4.2. -/
theorem Specification.measurableSet_extremePoints_gibbsStates_of_standardBorelSpace_provider
    {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (spec : Specification L Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    MeasurableSet {P : spec.gibbsStates | P.val ∈ extremePoints spec.gibbsStates} := by
  -- Standard Borel spaces are B-spaces (§4.2).
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply the measurable-extremes result for Gibbs states on a B-space.
  exact spec.measurableSet_extremePoints_gibbsStates_provider hΩ hcountablyCofinal

end ExtremeDecomposition

end
