-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.TerminalReward

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace KPZInvariance

theorem fourPath_fixed_scale_bounds (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) :
    ∃ C : ℝ≥0, ∀ y : EuclideanSpace ℝ (Fin 4),
      |fourPathPotential φ ε y| ≤ C ∧
      ‖fderiv ℝ (fourPathPotential φ ε) y‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fourPathPotential φ ε)) y‖ ≤ C ∧
      ‖fderiv ℝ (fourPathTerminalLog φ ε) y‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fourPathTerminalLog φ ε)) y‖ ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_fixed_scale_bounds_provider φ ε hε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
