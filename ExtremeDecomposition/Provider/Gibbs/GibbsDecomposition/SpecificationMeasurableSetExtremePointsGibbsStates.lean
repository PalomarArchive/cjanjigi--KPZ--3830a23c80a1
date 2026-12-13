module

public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsSeparableClass
public import ExtremeDecomposition.Provider.Spec.Specification.SpecificationTailIsHSufficientAndAsymptoticallyHSufficient
public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionOfHsufficient

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- The extreme Gibbs states form a measurable trace class, by Dynkin
Theorems 5.1 and 3.1 applied to the tail field (class 1.1.B). -/
theorem Specification.measurableSet_extremePoints_gibbsStates_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    MeasurableSet {P : spec.gibbsStates | P.val ∈ extremePoints spec.gibbsStates} := by
  -- The B-space hypothesis supplies the separability required by Theorem 3.1.
  have hsep : IsSeparableClass spec.gibbsStates :=
    spec.gibbsStates_isSeparableClass_provider hΩ
  -- Theorem 5.1 makes the tail field H-sufficient for this same Gibbs class.
  have hsuff : IsHSufficient spec.gibbsStates spec.tailField :=
    (spec.tail_isHSufficient_and_asymptoticallyHSufficient_provider hΩ
      hcountablyCofinal).1
  -- The measurable-extremes clause of Theorem 3.1 gives the conclusion.
  exact (decomposition_of_hsufficient_provider spec.gibbsStates spec.tailField hsep hsuff).1

end ExtremeDecomposition

end
