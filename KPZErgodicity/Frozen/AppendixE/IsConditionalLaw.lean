module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The conditional probabilities `ρ_ω` given the base, characterized by `skew`.
No particular version is selected. Every displayed real integral includes integrability. -/
def is_conditional_law
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω}
    (ρ : Measure (Ω × X)) (μ : Ω → ProbabilityMeasure X) : Prop :=
  Measurable μ ∧ ∀ Ψ : Ω × X → ℝ, Measurable Ψ →
    (∃ C : ℝ, ∀ z, |Ψ z| ≤ C) →
    Integrable Ψ ρ ∧
    (∀ ω, Integrable (fun x => Ψ (ω, x)) (μ ω : Measure X)) ∧
    Integrable (fun ω => ∫ x, Ψ (ω, x) ∂(μ ω : Measure X)) 𝔓 ∧
    (∫ z, Ψ z ∂ρ) = ∫ ω, (∫ x, Ψ (ω, x) ∂(μ ω : Measure X)) ∂𝔓

end KPZErgodicity.AppendixE

end
