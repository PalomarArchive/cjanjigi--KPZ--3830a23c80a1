-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.Error

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem normalized_error_bound
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ (s : ℝ) (ν : StandardWienerLaw) (x : Fin 2 → ℝ),
        let π := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
        let J := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
          pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩
        let law := fun ω : firstMeetingDomain S b φ ε s T ν x =>
          polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩
        let error := fun ω => |∫ p, J p ∂law ω|
        (∀ᵐ ω ∂P, ω ∈ firstMeetingDomain S b φ ε s T ν x) ∧
        IsProbabilityMeasure π ∧ MeasurePreserving Subtype.val π P ∧
        (∀ᵐ ω ∂π, Integrable J (law ω)) ∧ Integrable error π ∧
        (∫ ω, error ω ∂π) ≤ C * Real.exp (C * (|x 0| + |x 1|)) * Real.sqrt ε.1 ∧
        (∫ ω, error ω ∂π) ≤ C * Real.exp (C * (|x 0| + |x 1|)) * Real.sqrt ε.1 *
          (1 + |Real.log ε.1|) ^ (1 / 4 : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.normalized_error_bound_provider T hT φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
