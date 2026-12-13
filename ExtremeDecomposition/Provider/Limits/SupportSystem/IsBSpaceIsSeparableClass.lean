module

public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceCountablyGenerated
public import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- The class of all probabilities on a B-space is separable, as in Dynkin §4.2. -/
theorem IsBSpace.isSeparableClass_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) : IsSeparableClass (Set.univ : Set (ProbabilityMeasure Ω)) := by
  -- The support system gives a countably generated field (§4.2).
  let : MeasurableSpace.CountablyGenerated Ω := hΩ.countablyGenerated_provider
  -- A countably generated field separates all probability measures (§3.1).
  exact all_probabilities_isSeparableClass_provider

end ExtremeDecomposition

end
