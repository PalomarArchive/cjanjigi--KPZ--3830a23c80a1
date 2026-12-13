-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.ProbabilitySpace.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevNoiseSigmaEq

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace GreensCDRP

theorem hermiteSobolev_noiseSigma_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : L2 → Ω → ℝ) :
    HermiteSobolev.noiseSigma P W = noiseSigma P W ⊥ ⊤ bot_lt_top :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GreensCDRP.hermiteSobolev_noiseSigma_eq_provider P W
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
