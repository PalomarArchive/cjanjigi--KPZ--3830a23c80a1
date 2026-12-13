-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace GreensCDRP

theorem hermiteSobolev_isWhiteNoise_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : L2 → Ω → ℝ) :
    HermiteSobolev.IsWhiteNoise P W ↔ IsWhiteNoise P W :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P W
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
