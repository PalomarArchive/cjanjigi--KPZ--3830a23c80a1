module

public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionOfHsufficient
public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsConvexClass
public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsSeparableClass
public import ExtremeDecomposition.Provider.Spec.Specification.SpecificationTailIsHSufficientAndAsymptoticallyHSufficient

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin 1.1.B: Gibbs states form a simplex by tail H-sufficiency
(Theorem 5.1) and the decomposition theorem (Theorem 3.1). -/
theorem Specification.gibbsStates_isSimplex_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    IsSimplex spec.gibbsStates := by
  -- The countable separating family restricts to the Gibbs class.
  have hsep := spec.gibbsStates_isSeparableClass_provider hΩ
  -- Theorem 5.1 supplies H-sufficiency of the tail field.
  have hsuff :=
    (spec.tail_isHSufficient_and_asymptoticallyHSufficient_provider hΩ hcountablyCofinal).1
  -- Theorem 3.1 gives the simplex assertion for this convex class.
  have hdecomp := decomposition_of_hsufficient_provider spec.gibbsStates spec.tailField hsep hsuff
  exact hdecomp.2.2 spec.gibbsStates_isConvexClass_provider

end ExtremeDecomposition

end
