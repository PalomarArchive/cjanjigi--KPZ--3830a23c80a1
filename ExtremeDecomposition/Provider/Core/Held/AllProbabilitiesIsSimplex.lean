module

public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionOfHsufficient
public import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass
public import ExtremeDecomposition.Provider.Core.Barycentre.AllProbabilitiesIsConvexClass

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §2.3(vi): on a countably generated field, all probability measures
form a simplex, by conditioning on the ambient field in Theorem 3.1. -/
theorem all_probabilities_isSimplex_provider {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] :
    IsSimplex (Set.univ : Set (ProbabilityMeasure Ω)) := by
  let Q : MarkovKernel Ω := ⟨Kernel.id, inferInstance⟩
  -- Conditioning on the whole field leaves every event indicator unchanged.
  have hcond : IsCommonConditionalKernel (Set.univ : Set (ProbabilityMeasure Ω))
      ‹MeasurableSpace Ω› Q := by
    refine ⟨le_refl _, ?_⟩
    intro P _ A hA
    have hint : Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) (P : Measure Ω) :=
      (integrable_const 1).indicator hA
    refine ⟨hint, ?_⟩
    rw [condExp_of_stronglyMeasurable (le_refl _)
      (stronglyMeasurable_const.indicator hA) hint]
    exact Filter.Eventually.of_forall fun ω => by
      classical
      by_cases hω : ω ∈ A <;> simp [Q, Kernel.id_apply, Measure.dirac_apply' ω hA, hω]
  -- Every identity-kernel row is a probability and hence belongs to the full class.
  have hrows : HasRowsInClass (Set.univ : Set (ProbabilityMeasure Ω)) Q := by
    intro P _
    exact Filter.Eventually.of_forall fun _ => Set.mem_univ _
  have hsuff : IsHSufficient (Set.univ : Set (ProbabilityMeasure Ω))
      ‹MeasurableSpace Ω› := ⟨Q, hcond, hrows⟩
  -- The countable separator and barycentric closure give the simplex via Theorem 3.1.
  exact (decomposition_of_hsufficient_provider _ _
    all_probabilities_isSeparableClass_provider hsuff).2.2
      all_probabilities_isConvexClass_provider

end ExtremeDecomposition

end
