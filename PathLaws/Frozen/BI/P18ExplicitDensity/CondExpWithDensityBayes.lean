-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ExplicitDensityAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem condExp_withDensity_bayes
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℳ : MeasurableSpace Ω) (hℳ : ℳ ≤ mΩ) (ρ : Ω → ℝ)
    (hρint : Integrable ρ P) (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω)
    (hρone : (∫ ω, ρ ω ∂P) = 1) (X : Ω → E)
    (hX : Integrable X (P.withDensity (fun ω => ENNReal.ofReal (ρ ω)))) :
    Integrable (fun ω => ρ ω • X ω) P ∧
      (P.withDensity (fun ω => ENNReal.ofReal (ρ ω)))[X | ℳ] =ᵐ[P]
        fun ω => (P[ρ | ℳ] ω)⁻¹ • P[(fun ω => ρ ω • X ω) | ℳ] ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.condExp_withDensity_bayes_provider ℳ hℳ ρ hρint hρpos hρone X hX
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
