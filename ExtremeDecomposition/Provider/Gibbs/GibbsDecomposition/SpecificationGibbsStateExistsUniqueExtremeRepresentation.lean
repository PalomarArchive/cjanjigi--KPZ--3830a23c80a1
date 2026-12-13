module

public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsSimplex

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin 1.1.B: each Gibbs state has a unique representing probability
concentrated on the extreme Gibbs states, by Theorems 5.1 and 3.1. -/
theorem Specification.gibbsState_exists_unique_extreme_representation_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (hP : IsGibbsState spec P) :
    ∃! μ : ProbabilityMeasure spec.gibbsStates,
      IsBarycentre spec.gibbsStates μ P ∧
      IsConcentratedOn μ {R : spec.gibbsStates | R.val ∈ extremePoints spec.gibbsStates} := by
  -- Theorems 5.1 and 3.1 give the simplex of Gibbs states.
  have hsimplex := spec.gibbsStates_isSimplex_provider hΩ hcountablyCofinal
  -- Apply its unique representation clause to the given Gibbs state.
  exact hsimplex.2.2 ⟨P, hP⟩

end ExtremeDecomposition

end
