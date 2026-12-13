module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

def is_stochastically_dominated {a b : ℝ}
    (μ ν : Measure C(Set.Icc a b, ℝ)) : Prop :=
  ∀ F : C(Set.Icc a b, ℝ) → ℝ, Measurable F →
    (∃ C : ℝ, ∀ p, |F p| ≤ C) → Monotone F →
    Integrable F μ ∧ Integrable F ν ∧ (∫ p, F p ∂μ) ≤ (∫ p, F p ∂ν)

end PathLaws

end
