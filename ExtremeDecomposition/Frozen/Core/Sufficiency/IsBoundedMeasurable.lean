module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsBoundedMeasurable {Ω : Type*} (m : MeasurableSpace Ω) (f : Ω → ℝ) : Prop :=
  @Measurable Ω ℝ m inferInstance f ∧ ∃ C : ℝ, ∀ ω : Ω, |f ω| ≤ C

end ExtremeDecomposition

end
