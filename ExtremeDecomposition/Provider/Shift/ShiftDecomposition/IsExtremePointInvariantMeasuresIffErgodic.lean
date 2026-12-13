module

public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsExtremePointInvariantMeasuresIffIsTrivialOn
public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsTrivialOnInvariantsIffErgodic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- In Dynkin §6.1, Theorem 3.1 applied to Lemma 6.1 identifies the extreme
invariant probabilities with the ergodic probabilities in Mathlib's sense. -/
theorem isExtremePoint_invariantMeasures_iff_ergodic_provider {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) (P : ProbabilityMeasure Ω) :
    IsExtremePoint (invariantMeasures (shiftKernel T hT)) P ↔
      Ergodic T (P : Measure Ω) := by
  -- Both directions first supply membership in the invariant class.
  constructor
  · intro hext
    have hP : P ∈ invariantMeasures (shiftKernel T hT) := hext.1
    -- Theorem 3.1 and Lemma 6.1 give triviality of the invariant field.
    have htriv :=
      (isExtremePoint_invariantMeasures_iff_isTrivialOn_provider hΩ T hT P hP).mp hext
    exact (isTrivialOn_invariants_iff_ergodic_provider T hT P hP).mp htriv
  · intro herg
    have hP : P ∈ invariantMeasures (shiftKernel T hT) :=
      (isInvariantMeasure_shiftKernel_iff_measurePreserving_provider T hT P).mpr
        herg.toMeasurePreserving
    -- Ergodicity gives triviality, hence extremality by the same criterion.
    have htriv := (isTrivialOn_invariants_iff_ergodic_provider T hT P hP).mpr herg
    exact (isExtremePoint_invariantMeasures_iff_isTrivialOn_provider hΩ T hT P hP).mpr htriv

end ExtremeDecomposition

end
