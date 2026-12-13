module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace GaussianAnalysis

def TimeCellsCoverSupport {S : Type*} [MeasurableSpace S] {m : ℕ}
    (ν : Measure S) (C : Fin m → Set ℝ)
    (k : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) : Prop :=
  ∀ᵐ z ∂((volume : Measure ℝ).prod ν), k z ≠ 0 → ∃ i, z.1 ∈ C i

end GaussianAnalysis

end
