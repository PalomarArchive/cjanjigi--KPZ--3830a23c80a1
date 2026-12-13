module

public import KPZHorizon.SHE.InitialProfiles

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- H ZZf and KH-E29: initial-data adapter. -/
theorem she_brownian_initial_moments_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (hB : PathLaws.IsTwoSidedBrownianReal B P)
    (β : PathLaws.Queues.PositiveTemperature) (lam p : ℝ) (hp : 0 < p) (x : ℝ) :
    Integrable (fun ω => Real.exp (p * β.1 * (B ω x + lam * x))) P ∧
      (∫ ω, Real.exp (p * β.1 * (B ω x + lam * x)) ∂P) =
        Real.exp (p * β.1 * lam * x + (p * β.1) ^ 2 * |x| / 2) :=
by
  exact she_brownian_initial_moments_core P B hB β lam p hp x

end KPZHorizon

end
