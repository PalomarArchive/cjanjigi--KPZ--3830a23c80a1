module

public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace
public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsExtremePointInvariantMeasuresIffIsTrivialOn

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1 applied to Lemma 6.1 on a standard Borel space:
an invariant law is extreme exactly when its invariant field is trivial. -/
theorem isExtremePoint_iff_isTrivialOn_of_standardBorelSpace_provider {Ω : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) (hP : P ∈ invariantMeasures (shiftKernel T hT)) :
    IsExtremePoint (invariantMeasures (shiftKernel T hT)) P ↔
      IsTrivialOn P (MeasurableSpace.invariants T) := by
  -- Section 4.2 supplies the B-space witness for a standard Borel space.
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply Theorem 3.1 and Lemma 6.1 through the B-space criterion.
  exact isExtremePoint_invariantMeasures_iff_isTrivialOn_provider hΩ T hT P hP

end ExtremeDecomposition

end
