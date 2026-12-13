-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ExplicitDensityAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem density_martingale_of_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (ρ : Ω → ℝ)
    (hρint : Integrable ρ P) (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω)
    (hρone : (∫ ω, ρ ω ∂P) = 1)
    (L : Iic T → Ω → ℝ)
    (hLmeas : ∀ u, Measurable[ℱ u.1] (L u))
    (hLcond : ∀ u : Iic T, P[ρ | ℱ u.1] =ᵐ[P] L u) :
    Martingale L (finiteHorizonFiltration ℱ T) P ∧
      (∀ u : Iic T, Integrable (L u) P ∧
        (∫ ω, L u ω ∂P) = 1 ∧ (∀ᵐ ω ∂P, 0 < L u ω)) ∧
      IsProbabilityMeasure (P.withDensity (fun ω => ENNReal.ofReal (ρ ω))) ∧
      P ≪ P.withDensity (fun ω => ENNReal.ofReal (ρ ω)) ∧
      P.withDensity (fun ω => ENNReal.ofReal (ρ ω)) ≪ P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.density_martingale_of_condExp_provider ℱ T ρ hρint hρpos hρone L hLmeas hLcond
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
