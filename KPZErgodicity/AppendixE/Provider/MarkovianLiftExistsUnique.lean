module

public import KPZErgodicity.AppendixE.Provider.LiftUniqueOfFourConditions
public import KPZErgodicity.AppendixE.Provider.PullbackLimitAndCovariance

/-! Construction and uniqueness of the Markovian invariant lift with prescribed marginal (`1to1`). -/

@[expose] public section

universe u v

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `1to1`: a stationary state law has exactly one Markovian invariant lift with that marginal. -/
theorem markovian_lift_exists_unique_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P) :
    ∃! ρ : Measure (Ω × X),
      D.is_invariant ρ ∧ is_markovian B ρ ∧ ρ.map Prod.snd = (P : Measure X) := by
  -- The pullback construction supplies existence and the required marginal.
  obtain ⟨_ν, _hν, _hlim, _hcov, ρ, _hdis, hρ, hM, hρP⟩ :=
    pullback_limit_and_covariance_provider D P hP
  have hlift : IsMarkovianInvariantLift D P ρ := ⟨hρ, hM, hρP⟩
  refine ⟨ρ, hlift, ?_⟩
  intro ρ' hρ'
  obtain ⟨μ', hpast, hcond⟩ := hρ'.2.1
  rw [← PathLaws.probabilityMeasure_borel_eq] at hpast
  -- A Markovian competitor satisfies all four printed uniqueness conditions.
  exact lift_unique_of_four_conditions_provider
    D P hP ρ ρ' hρ hM hρP hρ'.1.1 hρ'.1.2.1 hρ'.1.2.2 μ' hcond
    (past_tests_of_measurable B μ' hpast) hρ'.2.2

end KPZErgodicity.AppendixE

end
