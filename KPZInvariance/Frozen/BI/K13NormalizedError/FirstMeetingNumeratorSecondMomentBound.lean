-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.Error

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem firstMeetingNumerator_second_moment_bound
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ (s : ℝ) (ν : StandardWienerLaw) (x : Fin 2 → ℝ),
        let π := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
        Integrable (fun ω => firstMeetingNumerator S b φ ε s T ν x ω ^ 2) π ∧
        (∫ ω, firstMeetingNumerator S b φ ε s T ν x ω ^ 2 ∂π) ≤
          C * Real.exp (C * (|x 0| + |x 1|)) * ε.1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.firstMeetingNumerator_second_moment_bound_provider T hT φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
