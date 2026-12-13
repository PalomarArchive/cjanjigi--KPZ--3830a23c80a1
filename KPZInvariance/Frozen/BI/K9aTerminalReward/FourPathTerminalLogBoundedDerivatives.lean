-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.TerminalReward

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace KPZInvariance

theorem fourPathTerminalLog_bounded_derivatives (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ y : EuclideanSpace ℝ (Fin 4),
      ‖iteratedFDeriv ℝ n (fourPathTerminalLog φ ε) y‖ ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPathTerminalLog_bounded_derivatives_provider φ ε hε n hn
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
