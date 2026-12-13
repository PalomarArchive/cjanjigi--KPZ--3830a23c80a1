module

public import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis.MultipleIntegral

def IsAtomlessMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) : Prop :=
  ∀ s, MeasurableSet s → 0 < μ s →
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s

end GaussianAnalysis.MultipleIntegral

end
