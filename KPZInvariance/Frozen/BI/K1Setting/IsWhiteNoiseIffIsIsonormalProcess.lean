-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem isWhiteNoise_iff_isIsonormalProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) :
    GreensCDRP.IsWhiteNoise P W ↔ GaussianAnalysis.IsIsonormalProcess P W :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.isWhiteNoise_iff_isIsonormalProcess_provider P W
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
