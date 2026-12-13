-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeeting

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem firstMeeting_reduction {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    ∀ᵐ ω ∂P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω),
      let J := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
        pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩
          ⟨⟨T, le_rfl⟩, T.2⟩
      let π := polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩
      Integrable (fun p => pairPathWeight S b φ ε s T p ω.1 * J p)
        (referencePairLaw ν T x) ∧
      Integrable J π ∧
      (∫ p, pairPathWeight S b φ ε s T p ω.1 * J p ∂referencePairLaw ν T x) =
        firstMeetingNumerator S b φ ε s T ν x ω ∧
      (∫ p, J p ∂π) = firstMeetingNumerator S b φ ε s T ν x ω /
        ((mollifiedPartition S b φ ε s T ν (x 0) ω.1).toReal *
          (mollifiedPartition S b φ ε s T ν (x 1) ω.1).toReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.firstMeeting_reduction_provider P S b φ ε hε s T hT ν x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
