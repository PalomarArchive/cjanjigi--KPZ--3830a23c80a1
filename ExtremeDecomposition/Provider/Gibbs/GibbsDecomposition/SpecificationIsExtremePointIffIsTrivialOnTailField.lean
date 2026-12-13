module

public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsSeparableClass
public import ExtremeDecomposition.Provider.Spec.Specification.SpecificationTailIsHSufficientAndAsymptoticallyHSufficient
public import ExtremeDecomposition.Provider.Core.Decomposition.IsExtremePointIffIsTrivialOn

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin Theorems 5.1 and 3.1: a Gibbs state is extreme exactly when
it is trivial on the specification's tail field (class 1.1.B). -/
theorem Specification.isExtremePoint_iff_isTrivialOn_tailField_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (hP : IsGibbsState spec P) :
    IsExtremePoint spec.gibbsStates P ↔ IsTrivialOn P spec.tailField := by
  -- The B-space assumption gives separability of the Gibbs class.
  have hsep := spec.gibbsStates_isSeparableClass_provider hΩ
  -- Theorem 5.1 makes the tail field H-sufficient for this class.
  have hsuff :=
    (spec.tail_isHSufficient_and_asymptoticallyHSufficient_provider hΩ hcountablyCofinal).1
  -- Theorem 3.1, steps 1° and 6°–7°, gives the criterion at the supplied state.
  exact isExtremePoint_iff_isTrivialOn_provider spec.gibbsStates spec.tailField
    hsep hsuff P hP

end ExtremeDecomposition

end
