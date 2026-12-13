-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ExplicitDensity

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem martingale_withDensity_of_density_smul
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (ρ : Ω → ℝ)
    (hρint : Integrable ρ P) (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω)
    (hρone : (∫ ω, ρ ω ∂P) = 1)
    (L : Iic T → Ω → ℝ)
    (hLcond : ∀ u : Iic T, P[ρ | ℱ u.1] =ᵐ[P] L u)
    (X : Iic T → Ω → E)
    (hXmeas : ∀ u, StronglyMeasurable[ℱ u.1] (X u))
    (hLX : Martingale (fun u ω => L u ω • X u ω)
      (finiteHorizonFiltration ℱ T) P) :
    Martingale X (finiteHorizonFiltration ℱ T)
      (P.withDensity (fun ω => ENNReal.ofReal (ρ ω))) ∧
      ∀ u : Iic T, Integrable (X u)
        (P.withDensity (fun ω => ENNReal.ofReal (ρ ω))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.martingale_withDensity_of_density_smul_provider ℱ T ρ hρint hρpos hρone L hLcond X hXmeas hLX
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
