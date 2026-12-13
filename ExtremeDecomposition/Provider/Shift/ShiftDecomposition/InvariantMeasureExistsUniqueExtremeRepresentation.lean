module

public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.InvariantMeasuresShiftKernelIsSimplex

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1 applied to Lemma 6.1: each invariant probability has a
unique barycentric representing law concentrated on the extreme invariant probabilities. -/
theorem invariantMeasure_exists_unique_extreme_representation_provider {Ω : Type*}
    [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) (hP : P ∈ invariantMeasures (shiftKernel T hT)) :
    ∃! μ : ProbabilityMeasure (invariantMeasures (shiftKernel T hT)),
      IsBarycentre (invariantMeasures (shiftKernel T hT)) μ P ∧
      IsConcentratedOn μ
        {R : invariantMeasures (shiftKernel T hT) |
          R.val ∈ extremePoints (invariantMeasures (shiftKernel T hT))} := by
  -- Theorem 3.1 and Lemma 6.1 give the simplex of invariant probabilities.
  have hsimplex := invariantMeasures_shiftKernel_isSimplex_provider hΩ T hT
  -- Specialize its unique representation to the supplied invariant probability.
  exact hsimplex.2.2 ⟨P, hP⟩

end ExtremeDecomposition

end
