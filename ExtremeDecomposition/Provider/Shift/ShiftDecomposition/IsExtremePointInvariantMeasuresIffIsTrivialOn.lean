module

public import ExtremeDecomposition.Provider.Core.Decomposition.IsExtremePointIffIsTrivialOn
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceIsSeparableClass
public import ExtremeDecomposition.Provider.Shift.Shift.ShiftCesaroIsAsymptoticallyHSufficient

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1 applied to Lemma 6.1: an invariant law on a B-space
is extreme among invariant laws exactly when it is trivial on the invariant field. -/
theorem isExtremePoint_invariantMeasures_iff_isTrivialOn_provider {Ω : Type*}
    [MeasurableSpace Ω] (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) (hP : P ∈ invariantMeasures (shiftKernel T hT)) :
    IsExtremePoint (invariantMeasures (shiftKernel T hT)) P ↔
      IsTrivialOn P (MeasurableSpace.invariants T) := by
  -- The B-space separating events also separate the invariant laws.
  have hsep : IsSeparableClass (invariantMeasures (shiftKernel T hT)) := by
    obtain ⟨𝒜, hcount, hmeas, hseparate⟩ := hΩ.isSeparableClass_provider
    exact ⟨𝒜, hcount, hmeas, fun R _ S _ h =>
      hseparate R (mem_univ R) S (mem_univ S) h⟩
  -- Lemma 6.1 gives H-sufficiency of the literal invariant field.
  have hsuff := (shift_cesaro_isAsymptoticallyHSufficient_provider hΩ T hT).2
  -- Theorem 3.1, steps 1° and 6°–7°, identifies extremality with triviality.
  exact isExtremePoint_iff_isTrivialOn_provider
    (invariantMeasures (shiftKernel T hT)) (MeasurableSpace.invariants T) hsep hsuff P hP

end ExtremeDecomposition

end
