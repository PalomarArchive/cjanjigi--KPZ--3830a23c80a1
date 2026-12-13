-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.BrownianGrowthExponent
public import PathLaws.Frozen.KH.BrownianTools.PolynomialBrownianEnvelope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLaws

@[expose] public section

open MeasureTheory Set
universe u v

namespace PathLaws

theorem measurable_polynomialBrownianEnvelope
    {Ω : Type u} [MeasurableSpace Ω]
    (θ : BrownianGrowthExponent) {n : ℕ}
    (B : Fin (n + 1) → Ω → C(ℝ, ℝ)) (hB : ∀ i, Measurable (B i)) :
    Measurable (fun ω => polynomialBrownianEnvelope θ (fun i => B i ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.measurable_polynomialBrownianEnvelope_provider θ B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
