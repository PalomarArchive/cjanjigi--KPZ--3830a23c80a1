-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeetingAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem supportEntryStop_characterization (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (∀ v : ℝ≥0, v < T → ((supportEntryStop φ ε p).1 ≤ v ↔
      ∃ u : Iic T, u.1 ≤ v ∧ pathDifference p.1 p.2 u ∈ tsupport (φ.covariance ε))) ∧
    ((supportEntryStop φ ε p).1 = T ↔
      ∀ u : Iic T, u.1 < T → pathDifference p.1 p.2 u ∉ tsupport (φ.covariance ε)) ∧
    ((∃ u : Iic T, pathDifference p.1 p.2 u ∈ tsupport (φ.covariance ε)) →
      pathDifference p.1 p.2 (supportEntryStop φ ε p) ∈ tsupport (φ.covariance ε)) ∧
    (pathDifference p.1 p.2 ⟨0, T.2⟩ ∈ tsupport (φ.covariance ε) →
      (supportEntryStop φ ε p).1 = 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.supportEntryStop_characterization_provider φ ε p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
