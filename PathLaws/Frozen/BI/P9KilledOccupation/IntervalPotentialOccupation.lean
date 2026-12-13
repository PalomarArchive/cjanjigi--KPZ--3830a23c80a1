module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def intervalPotentialOccupation {Ω : Type*}
    (V : ℝ → ℝ≥0) (X : ℝ≥0 → Ω → ℝ)
    (σ τ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ v : ℝ in Ioc (σ ω : ℝ) (τ ω : ℝ),
    (V (X v.toNNReal ω) : ℝ≥0∞)

end PathLaws

end
