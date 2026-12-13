-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.FirstMeeting

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem firstMeeting_cauchySchwarz {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    let μ := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
    let Z := fun (ω : firstMeetingDomain S b φ ε s T ν x) (i : Fin 2) =>
      (mollifiedPartition S b φ ε s T ν (x i) ω.1).toReal
    let A := fun ω : firstMeetingDomain S b φ ε s T ν x =>
      ∫ p, pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩
        ⟨⟨T, le_rfl⟩, T.2⟩
        ∂polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩
    (∀ᵐ ω ∂μ, Integrable
      (fun p => pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩
        ⟨⟨T, le_rfl⟩, T.2⟩)
      (polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩)) ∧
    Integrable (fun ω => |A ω|) μ ∧
    Integrable (fun ω => (Z ω 0 * Z ω 1) ^ (-2 : ℤ)) μ ∧
    Integrable (fun ω => firstMeetingNumerator S b φ ε s T ν x ω ^ 2) μ ∧
    (∫ ω, |A ω| ∂μ) ≤
      Real.sqrt (∫ ω, (Z ω 0 * Z ω 1) ^ (-2 : ℤ) ∂μ) *
        Real.sqrt (∫ ω, firstMeetingNumerator S b φ ε s T ν x ω ^ 2 ∂μ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.firstMeeting_cauchySchwarz_provider P S b φ ε hε s T hT ν x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
