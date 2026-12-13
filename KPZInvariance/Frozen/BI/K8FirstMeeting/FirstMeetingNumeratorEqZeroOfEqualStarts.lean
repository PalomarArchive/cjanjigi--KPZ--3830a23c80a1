-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeeting

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem firstMeetingNumerator_eq_zero_of_equal_starts
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω}
    (S : Setting P) (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) (x : Fin 2 → ℝ) (hx : x 0 = x 1)
    (ω : firstMeetingDomain S b φ ε s T ν x) :
    firstMeetingNumerator S b φ ε s T ν x ω = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.firstMeetingNumerator_eq_zero_of_equal_starts_provider S b φ ε s T ν x hx ω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
