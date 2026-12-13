module

public import KPZErgodicity.Frozen.AppendixC.InitialData.W1
public import KPZErgodicity.Frozen.AppendixC.InitialData.W2
public import KPZErgodicity.Frozen.AppendixC.InitialData.W3
public import KPZErgodicity.Frozen.AppendixC.InitialData.WZeroTail
public import KPZErgodicity.Frozen.AppendixC.InitialData.WZeroCore
public import KPZErgodicity.Frozen.AppendixC.InitialData.EventuallyLocallyIntegrable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter

noncomputable section

/-- The initial-data class `𝔽_λ` of `def:initF`, with the author's Q1 and Q7
rulings of 2026-12-10. Slices are Borel at every nonpositive time and locally
integrable at all sufficiently negative times, at every slope. Together with
the tail bounds, this gives positive finite Green superpositions at those times.
For nonzero slope, one cone width
works in `W1` and all the `W2` tests, and one witness works in `W3`. At zero,
one exterior width and one core radius work in `W''`. -/
def initialDataClass (lam : ℝ) : Set InitialDatum :=
  {f | (∀ r : NonpositiveTime, Measurable (f r)) ∧
    eventually_locally_integrable f ∧
    (lam ≠ 0 →
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < |lam| ∧ w1 f lam δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w2 f lam δ) ∧
      ∃ μ : ℝ, -1 < μ / lam ∧ w3 f lam μ) ∧
    (lam = 0 → ∃ δ₀ c : ℝ, 0 < δ₀ ∧ 0 < c ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w_zero_tail f δ ∧ w_zero_core f c)}

end

end KPZErgodicity.AppendixC

end
