-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.TerminalReward

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace KPZInvariance

theorem fourPathTerminalLog_smooth (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) :
    ContDiff ℝ ∞ (fourPathTerminalLog φ ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPathTerminalLog_smooth_provider φ ε hε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
