module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBase

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The base sampling condition for `syn=>uniq` under the author's Q5 ruling:
every positive-probability `𝒢`-event is visited at arbitrarily large backward
sampling times in `T`, almost surely. The full-probability event may depend on
the event being visited. -/
def WhiteNoiseBase.has_sampled_visits_on {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝔓 : MeasureTheory.Measure Ω} (B : WhiteNoiseBase 𝔓)
    (𝒢 : Set.Iic mΩ) (T : Set ℝ≥0) : Prop :=
  ∀ A : Set Ω, MeasurableSet[𝒢.1] A → 0 < 𝔓 A →
    ∀ᵐ ω ∂𝔓, ∀ N : ℕ, ∃ t ∈ T, (N : ℝ≥0) ≤ t ∧ B.theta (-(t : ℝ)) ω ∈ A

end KPZErgodicity.AppendixE

end
