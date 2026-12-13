module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The base `(Ω, 𝓕, ℙ, θ)` and slab fields `𝓕⁽ᵂ⁾_{a:b}` of `app:RDS`.
The group acts at each fixed real time; adjacent past and future fields are independent.
Bounded slabs generate the full noise field, and finite past slabs generate the past.
No ergodicity assumption on the ambient field `𝓕` is imposed. -/
structure WhiteNoiseBase {Ω : Type*} [mΩ : MeasurableSpace Ω] (𝔓 : Measure Ω) where
  theta : ℝ → Ω → Ω
  theta_zero : ∀ ω, theta 0 ω = ω
  theta_add : ∀ s t ω, theta (s + t) ω = theta s (theta t ω)
  measure_preserving : ∀ t, MeasurePreserving (theta t) 𝔓 𝔓
  slab : EReal → EReal → MeasurableSpace Ω
  slab_le : ∀ a b, slab a b ≤ mΩ
  /-- Augmented slabs contain all ambient measurable null events (`sec:prob-space`). -/
  slab_null : ∀ (a b : EReal) (A : Set Ω), a ≤ b → MeasurableSet A →
    𝔓 A = 0 → MeasurableSet[slab a b] A
  slab_mono : ∀ a b c d, a ≤ c → d ≤ b → slab c d ≤ slab a b
  slab_shift : ∀ (t : ℝ) a b,
    MeasurableSpace.comap (theta t) (slab a b) = slab (a + t) (b + t)
  independent : ∀ t : ℝ, Indep (slab ⊥ t) (slab t ⊤) 𝔓
  noise_exhaustion : (⨆ n : ℕ, slab (-(n : EReal)) n) = slab ⊥ ⊤
  past_exhaustion : (⨆ n : ℕ, slab (-(n : EReal)) 0) = slab ⊥ 0

end KPZErgodicity.AppendixE

end
