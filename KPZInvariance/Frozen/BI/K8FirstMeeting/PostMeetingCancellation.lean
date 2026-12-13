-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeeting

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem postMeeting_cancellation {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    Integrable (fun z => pairPathWeight S b φ ε s T z.2 z.1 * postMeetingJ φ ε z.2)
      (P.prod (referencePairLaw ν T x)) ∧
    ∀ᵐ ω ∂P,
      Integrable (fun p => pairPathWeight S b φ ε s T p ω * postMeetingJ φ ε p)
        (referencePairLaw ν T x) ∧
      (∫ p, pairPathWeight S b φ ε s T p ω * postMeetingJ φ ε p
        ∂referencePairLaw ν T x) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.postMeeting_cancellation_provider P S b φ ε hε s T hT ν x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
