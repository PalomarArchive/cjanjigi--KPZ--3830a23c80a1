module

public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceOfStandardBorelSpace
public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsExtremePointInvariantMeasuresIffErgodic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- For a standard Borel space, the extreme invariant probabilities are the
    ergodic probabilities, as in the comparison following Dynkin §6.1. -/
theorem isExtremePoint_iff_ergodic_of_standardBorelSpace_provider {Ω : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) :
    IsExtremePoint (invariantMeasures (shiftKernel T hT)) P ↔
      Ergodic T (P : Measure Ω) := by
  -- A standard Borel space has the support system required in Dynkin §4.2.
  have hΩ : IsBSpace Ω := isBSpace_of_standardBorelSpace_provider
  -- Apply the invariant-measure criterion of §6.1.
  exact isExtremePoint_invariantMeasures_iff_ergodic_provider hΩ T hT P

end ExtremeDecomposition

end
