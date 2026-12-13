module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure
public import ExtremeDecomposition.Provider.Shift.Shift.ShiftKernelActsOnMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- A probability is invariant under the shift kernel exactly when the underlying
transformation preserves it (Dynkin §6.1). -/
theorem isInvariantMeasure_shiftKernel_iff_measurePreserving_provider {Ω : Type*}
    [MeasurableSpace Ω] (T : Ω → Ω) (hT : Measurable T) (P : ProbabilityMeasure Ω) :
    IsInvariantMeasure (shiftKernel T hT) P ↔
      MeasurePreserving T (P : Measure Ω) (P : Measure Ω) := by
  -- The shift action is the pushforward described in §6.1.
  have haction := (shiftKernel_actsOnMeasure_provider T hT P).1
  have hmap := (shiftKernel_actsOnMeasure_provider T hT P).2
  constructor
  · intro hP
    -- Agreement on measurable events identifies the pushforward with P.
    have heq : Measure.map T (P : Measure Ω) = (P : Measure Ω) := by
      apply Measure.ext
      intro A hA
      rw [Measure.map_apply hT hA, ← hmap A hA]
      exact (haction A hA).2.trans (hP A hA).2.symm
    exact ⟨hT, heq⟩
  · intro hP
    -- Measure preservation turns the pushforward action into invariance.
    have heval (A : Set Ω) (hA : MeasurableSet A) :
        (P.map T : Measure Ω) A = (P : Measure Ω) A := by
      rw [hmap A hA, ← Measure.map_apply hT hA, hP.map_eq]
    intro A hA
    exact ⟨(haction A hA).1, (heval A hA).symm.trans (haction A hA).2⟩

end ExtremeDecomposition

end
