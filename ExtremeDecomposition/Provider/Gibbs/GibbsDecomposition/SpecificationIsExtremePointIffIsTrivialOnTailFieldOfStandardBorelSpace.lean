module

public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace
public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationIsExtremePointIffIsTrivialOnTailField

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin Theorems 5.1 and 3.1: on a standard Borel space, a Gibbs state is
extreme exactly when it is trivial on the specification's tail field. -/
theorem Specification.isExtremePoint_iff_isTrivialOn_tailField_of_standardBorelSpace_provider
    {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (spec : Specification L Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (hP : IsGibbsState spec P) :
    IsExtremePoint spec.gibbsStates P ↔ IsTrivialOn P spec.tailField := by
  -- A standard Borel space is a B-space.
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply the Gibbs extremality criterion on the resulting B-space.
  exact spec.isExtremePoint_iff_isTrivialOn_tailField_provider hΩ hcountablyCofinal P hP

end ExtremeDecomposition

end
