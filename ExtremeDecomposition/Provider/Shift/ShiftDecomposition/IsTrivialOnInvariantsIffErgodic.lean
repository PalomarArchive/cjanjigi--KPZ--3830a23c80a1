module

public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsTrivialOnInvariantsIffPreErgodic
public import ExtremeDecomposition.Provider.Shift.Shift.IsInvariantMeasureShiftKernelIffMeasurePreserving
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- For a shift-invariant probability, triviality of the invariant field is
 equivalent to ergodicity in Mathlib's sense (Dynkin §6.1). -/
theorem isTrivialOn_invariants_iff_ergodic_provider {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T)
    (P : ProbabilityMeasure Ω) (hP : P ∈ invariantMeasures (shiftKernel T hT)) :
    IsTrivialOn P (MeasurableSpace.invariants T) ↔ Ergodic T (P : Measure Ω) := by
  -- Shift invariance supplies measure preservation.
  have hpres : MeasurePreserving T (P : Measure Ω) (P : Measure Ω) :=
    (isInvariantMeasure_shiftKernel_iff_measurePreserving_provider T hT P).mp hP
  -- The invariant-field zero-one condition is pre-ergodicity.
  have hpre := isTrivialOn_invariants_iff_preErgodic_provider T P
  constructor
  · intro h
    exact ⟨hpres, hpre.mp h⟩
  · intro h
    exact hpre.mpr h.toPreErgodic

end ExtremeDecomposition

end
