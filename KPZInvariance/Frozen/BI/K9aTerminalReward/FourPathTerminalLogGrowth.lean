-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.TerminalReward

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace KPZInvariance

theorem fourPathTerminalLog_growth (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1)
    (y : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ fourPathTerminalLog φ ε y ∧
      fourPathTerminalLog φ ε y ≤ 2 * ∑ i : Fin 4, |y i| :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPathTerminalLog_growth_provider φ ε hε y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
