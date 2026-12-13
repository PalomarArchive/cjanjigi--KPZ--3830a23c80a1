module

public import KPZHorizon.SHE.InitialProfiles

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- H ZZf and KH-E29: admissibility and moments of Brownian exponential data. -/
theorem she_brownian_initial_data_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (hB : PathLaws.IsTwoSidedBrownianReal B P)
    (β : PathLaws.Queues.PositiveTemperature) (lam : ℝ) :
    (∀ᵐ ω ∂P, GreensCDRP.she_initial_data (sheBrownianInitialProfile β (B ω) lam)) ∧
      GreensCDRP.HasExponentiallyBoundedInitialMoments P
        (fun ω => sheBrownianInitialProfile β (B ω) lam) :=
by
  exact she_brownian_initial_data_core P B hB β lam

end KPZHorizon

end
