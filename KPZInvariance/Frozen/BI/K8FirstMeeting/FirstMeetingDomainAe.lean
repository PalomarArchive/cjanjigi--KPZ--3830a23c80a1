-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeeting

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem firstMeetingDomain_ae {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    MeasurableSet (firstMeetingDomain S b φ ε s T ν x) ∧
    (∀ᵐ ω ∂P, ω ∈ firstMeetingDomain S b φ ε s T ν x) ∧
    IsProbabilityMeasure
      (P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)) ∧
    MeasurePreserving (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
      (P.comap Subtype.val) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.firstMeetingDomain_ae_provider P S b φ ε hε s T hT ν x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
