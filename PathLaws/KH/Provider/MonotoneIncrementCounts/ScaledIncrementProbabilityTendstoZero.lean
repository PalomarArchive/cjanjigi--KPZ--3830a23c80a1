module

public import PathLaws.Monotone.IncrementCounts

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

universe u

namespace PathLaws.Monotone

/-- H, `lem:jumpscond` and `eqn:cont_in_prob`: stationary increments, monotonicity,
continuity and an integrable total increment imply the scaled exceedance limit. -/
theorem scaled_increment_probability_tendsto_zero_provider
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ) (hX : ∀ t : ℝ, Measurable (X t))
    (hstat : has_stationary_increments X P)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun t : ℝ => X t ω))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ => X t ω))
    (hint : Integrable (fun ω => X 1 ω - X 0 ω) P)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) *
      P.real (incrementExceedanceEvent X 0 (((n : ℕ) : ℝ)⁻¹) ε))
      atTop (𝓝 0) := by
  exact scaled_increment_probability_tendsto_zero_of_continuous
    P X hX hstat hmono hcont hint ε hε

end PathLaws.Monotone

end
