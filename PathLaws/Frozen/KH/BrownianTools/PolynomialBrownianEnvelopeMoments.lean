-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.BrownianGrowthExponent
public import PathLaws.Frozen.KH.BrownianTools.PolynomialBrownianEnvelope
public import PathLaws.Brownian.TwoSided
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set ENNReal
universe u v

namespace PathLaws

theorem polynomial_brownian_envelope_moments
    {Ω : Type u} [MeasurableSpace Ω]
    (θ : BrownianGrowthExponent) {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P) :
    (∀ᵐ ω ∂P, polynomialBrownianEnvelope θ (fun i => B i ω) ≠ ∞) ∧
      ∀ p : ℝ, 0 ≤ p → Integrable
        (fun ω => (polynomialBrownianEnvelope θ (fun i => B i ω)).toReal ^ p) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.polynomial_brownian_envelope_moments_provider θ P B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
