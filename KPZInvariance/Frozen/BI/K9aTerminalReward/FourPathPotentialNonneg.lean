-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.TerminalReward

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace KPZInvariance

theorem fourPathPotential_nonneg (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1)
    (y : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ fourPathPotential φ ε y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPathPotential_nonneg_provider φ ε hε y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
