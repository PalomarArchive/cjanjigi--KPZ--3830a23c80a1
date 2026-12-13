module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

def IsCofinalSequence {L : Type*} [Preorder L] (Λn : ℕ → L) : Prop :=
  ∀ Λ : L, ∃ n : ℕ, Λ ≤ Λn n

end ExtremeDecomposition

end
