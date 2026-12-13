module

public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceCountablyGenerated
public import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Gibbs states on a B-space are separated by countably many measurable events,
as follows from Dynkin §4.2 and §3.1. -/
theorem Specification.gibbsStates_isSeparableClass_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) :
    IsSeparableClass spec.gibbsStates := by
  -- The support system generates a countably generated ambient field (§4.2).
  let : MeasurableSpace.CountablyGenerated Ω := hΩ.countablyGenerated_provider
  -- On this field, countably many events separate all probabilities (§3.1).
  have hsep := all_probabilities_isSeparableClass_provider (Ω := Ω)
  obtain ⟨𝒜, hcount, hmeas, hdistinguish⟩ := hsep
  -- The same events separate the subclass of Gibbs states.
  refine ⟨𝒜, hcount, hmeas, ?_⟩
  intro P _ R _ hagree
  exact hdistinguish P (Set.mem_univ P) R (Set.mem_univ R) hagree

end ExtremeDecomposition

end
