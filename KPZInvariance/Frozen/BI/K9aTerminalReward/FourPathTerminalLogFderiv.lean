-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.TerminalReward

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace KPZInvariance

theorem fourPathTerminalLog_fderiv (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1)
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    fderiv ℝ (fourPathTerminalLog φ ε) y
        (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      ∑ j : Fin 4, inner ℝ (φ.slopeTest ε (y i)) (φ.intervalTest ε (y j)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPathTerminalLog_fderiv_provider φ ε hε y i
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
