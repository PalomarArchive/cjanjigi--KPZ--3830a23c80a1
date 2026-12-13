-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeetingAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem covariance_before_supportEntry (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (∀ v : Iic T, v < supportEntryStop φ ε p →
      φ.covariance ε (pathDifference p.1 p.2 v) = 0) ∧
    ∀ᵐ v ∂PathLaws.occupationTimeMeasure T,
      (if 0 < v.1 ∧ v ≤ supportEntryStop φ ε p then
        φ.covariance ε (pathDifference p.1 p.2 v) else 0) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.covariance_before_supportEntry_provider φ ε p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
