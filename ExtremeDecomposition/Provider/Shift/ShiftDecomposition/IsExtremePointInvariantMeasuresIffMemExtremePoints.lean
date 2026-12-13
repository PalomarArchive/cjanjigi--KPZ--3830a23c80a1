module

public import Mathlib.Dynamics.Ergodic.Extreme
public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsExtremePointInvariantMeasuresIffErgodic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- For the invariant probabilities in Dynkin §6.1, barycentric extremality agrees
with Mathlib's extreme-point criterion, by their common ergodicity criterion. -/
theorem isExtremePoint_invariantMeasures_iff_mem_extremePoints_provider {Ω : Type*}
    [MeasurableSpace Ω] (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) :
    IsExtremePoint (invariantMeasures (shiftKernel T hT)) P ↔
      (P : Measure Ω) ∈ Set.extremePoints ℝ≥0∞
        {ν : Measure Ω | MeasurePreserving T ν ν ∧ IsProbabilityMeasure ν} := by
  -- Theorem 3.1 and Lemma 6.1 identify barycentric extremality with ergodicity.
  have hErgodic := isExtremePoint_invariantMeasures_iff_ergodic_provider hΩ T hT P
  -- Mathlib identifies the same ergodic probabilities with its extreme points.
  exact hErgodic.trans Ergodic.iff_mem_extremePoints

end ExtremeDecomposition

end
