-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.Queues.IsReciprocalExponentialFunctional
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
import KPZHorizon.InputsLaw

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws

universe u

namespace KPZHorizon

theorem reciprocal_exponential_functional_gamma
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B P)
    (β : PositiveTemperature) (lam : ℝ) (hlam : 0 < lam) :
    ∃ X : Ω → ℝ,
      (∀ᵐ ω ∂P, is_reciprocal_exponential_functional β lam (B ω) (X ω)) ∧
      HasLaw X (gammaMeasure (lam * β.1⁻¹) (β.1 ^ 2)⁻¹) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.reciprocal_exponential_functional_gamma_provider P B hB β lam hlam
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
