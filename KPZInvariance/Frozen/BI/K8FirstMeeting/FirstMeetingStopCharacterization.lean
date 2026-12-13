-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeetingAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem firstMeetingStop_characterization (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (∀ v : ℝ≥0, v < T → ((firstMeetingStop p).1 ≤ v ↔
      ∃ u : Iic T, u.1 ≤ v ∧ pathDifference p.1 p.2 u = 0)) ∧
    ((firstMeetingStop p).1 = T ↔
      ∀ u : Iic T, u.1 < T → pathDifference p.1 p.2 u ≠ 0) ∧
    ((∃ u : Iic T, pathDifference p.1 p.2 u = 0) →
      pathDifference p.1 p.2 (firstMeetingStop p) = 0) ∧
    (pathDifference p.1 p.2 ⟨0, T.2⟩ = 0 →
      (supportEntryStop φ ε p).1 = 0 ∧ (firstMeetingStop p).1 = 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.firstMeetingStop_characterization_provider φ ε p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
