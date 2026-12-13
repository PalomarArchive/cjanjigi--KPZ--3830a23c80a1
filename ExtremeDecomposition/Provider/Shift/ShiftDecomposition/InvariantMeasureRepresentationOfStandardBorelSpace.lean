module

public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace
public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.InvariantMeasureExistsUniqueExtremeRepresentation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1 and Lemma 6.1: an invariant probability on a standard
Borel space has a unique representation concentrated on extreme invariant probabilities. -/
theorem invariantMeasure_representation_of_standardBorelSpace_provider {Ω : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) (hP : P ∈ invariantMeasures (shiftKernel T hT)) :
    ∃! μ : ProbabilityMeasure (invariantMeasures (shiftKernel T hT)),
      IsBarycentre (invariantMeasures (shiftKernel T hT)) μ P ∧
      IsConcentratedOn μ
        {R : invariantMeasures (shiftKernel T hT) |
          R.val ∈ extremePoints (invariantMeasures (shiftKernel T hT))} := by
  -- A standard Borel space is a B-space (§4.2).
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply the invariant-measure representation from Theorem 3.1 and Lemma 6.1.
  exact invariantMeasure_exists_unique_extreme_representation_provider hΩ T hT P hP

end ExtremeDecomposition

end
