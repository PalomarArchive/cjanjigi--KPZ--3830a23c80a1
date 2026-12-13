-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.BrownianGrowthExponent
public import PathLaws.Frozen.KH.BrownianTools.PolynomialBrownianEnvelope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PathLaws.Brownian.DriftedLawsAux

@[expose] public section

open Set ENNReal
universe u v

namespace PathLaws

theorem polynomialBrownianEnvelope_bound
    (θ : BrownianGrowthExponent) {n : ℕ}
    (w : Fin (n + 1) → C(ℝ, ℝ)) (hfin : polynomialBrownianEnvelope θ w ≠ ∞) :
    1 ≤ (polynomialBrownianEnvelope θ w).toReal ∧
      ∀ i t, |w i t| ≤
        (polynomialBrownianEnvelope θ w).toReal * (1 + |t| ^ (θ : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.polynomialBrownianEnvelope_bound_provider θ w hfin
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
