-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.BrownianGrowthExponent
public import PathLaws.Frozen.KH.BrownianTools.PolynomialBrownianEnvelope
public import PathLaws.Brownian.TwoSided
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set ENNReal NNReal
universe u v

namespace PathLaws

theorem polynomial_brownian_envelope_tail
    (θ : BrownianGrowthExponent) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (B : Fin (n + 1) → Ω → C(ℝ, ℝ)),
        (∀ i, IsTwoSidedBrownianReal (B i) P) →
        AEMeasurable (fun ω => polynomialBrownianEnvelope θ (fun i => B i ω)) P ∧
        (∀ᵐ ω ∂P, polynomialBrownianEnvelope θ (fun i => B i ω) ≠ ∞) ∧
        ∀ u : ℝ, 1 ≤ u →
          P {ω | ENNReal.ofReal u < polynomialBrownianEnvelope θ (fun i => B i ω)} ≤
            ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.polynomial_brownian_envelope_tail_provider θ n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
