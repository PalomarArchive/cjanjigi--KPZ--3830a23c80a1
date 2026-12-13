module

public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace
public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsExtremePointInvariantMeasuresIffMemExtremePoints

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- On a standard Borel space, extremality for the invariant probabilities
agrees with Mathlib's extreme points, by the §6.1 comparison. -/
theorem isExtremePoint_iff_mem_extremePoints_of_standardBorelSpace_provider
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) (P : ProbabilityMeasure Ω) :
    IsExtremePoint (invariantMeasures (shiftKernel T hT)) P ↔
      (P : Measure Ω) ∈ Set.extremePoints ℝ≥0∞
        {ν : Measure Ω | MeasurePreserving T ν ν ∧ IsProbabilityMeasure ν} := by
  -- Section 4.2 gives the B-space witness on every standard Borel space.
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- The invariant-measure criterion identifies both sides through ergodicity.
  exact isExtremePoint_invariantMeasures_iff_mem_extremePoints_provider hΩ T hT P

end ExtremeDecomposition

end
