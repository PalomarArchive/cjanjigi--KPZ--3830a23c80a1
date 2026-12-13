module

public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Dynamics.Ergodic.Ergodic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsTrivialOn

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- For the literal invariant field of Dynkin §6.1, triviality of a probability
law is equivalent to Mathlib's pre-ergodicity condition. -/
theorem isTrivialOn_invariants_iff_preErgodic_provider {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → Ω) (P : ProbabilityMeasure Ω) :
    IsTrivialOn P (MeasurableSpace.invariants T) ↔ PreErgodic T (P : Measure Ω) := by
  constructor
  · intro h
    constructor
    intro A hA hTA
    -- Literal invariant events belong to Dynkin's invariant field.
    have hfield : MeasurableSet[MeasurableSpace.invariants T] A :=
      MeasurableSpace.measurableSet_invariants.mpr ⟨hA, hTA⟩
    have hzeroone := h.2 A hfield
    -- Probability one is equivalent to a null complement.
    rw [Filter.eventuallyEmptyOrUniv_iff']
    simpa [hA] using hzeroone
  · intro h
    refine ⟨MeasurableSpace.invariants_le T, ?_⟩
    intro A hA
    -- Mathlib's zero-one law applies to the same literal invariant events.
    have hinvariant := MeasurableSpace.measurableSet_invariants.mp hA
    exact h.prob_eq_zero_or_one hinvariant.1 hinvariant.2

end ExtremeDecomposition

end
