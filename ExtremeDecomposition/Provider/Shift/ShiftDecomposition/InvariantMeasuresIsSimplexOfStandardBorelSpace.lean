module

public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace
public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.InvariantMeasuresShiftKernelIsSimplex

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1 and Lemma 6.1: invariant probabilities of a measurable
shift on a standard Borel space form a simplex. -/
theorem invariantMeasures_isSimplex_of_standardBorelSpace_provider {Ω : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : Ω → Ω) (hT : Measurable T) :
    IsSimplex (invariantMeasures (shiftKernel T hT)) := by
  -- The standard Borel space is a B-space by §4.2.
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply the invariant-measure simplex theorem to this B-space.
  exact invariantMeasures_shiftKernel_isSimplex_provider hΩ T hT

end ExtremeDecomposition

end
