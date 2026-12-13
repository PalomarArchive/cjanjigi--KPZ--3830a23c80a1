-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.SecondMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPath_signed_fubini {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
    let X := fourReferencePaths T (replicaStarts x)
    let π := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
    let integrand := fun (w : Fin 4 → C(ℝ≥0, ℝ)) (ω : Ω) =>
      (∏ i : Fin 4, pathWeight S b φ ε s T (X w i) ω) * fourPathJProduct φ ε (X w)
    Integrable (fun z : Ω × (Fin 4 → C(ℝ≥0, ℝ)) => integrand z.2 z.1) (P.prod μ) ∧
    (∀ᵐ ω ∂π, Integrable (fun w => integrand w ω.1) μ ∧
      firstMeetingNumerator S b φ ε s T ν x ω ^ 2 = ∫ w, integrand w ω.1 ∂μ) ∧
    Integrable (fun ω => firstMeetingNumerator S b φ ε s T ν x ω ^ 2) π ∧
    (∀ w, Integrable (integrand w) P) ∧
    Integrable (fun w => ∫ ω, integrand w ω ∂P) μ ∧
    (∫ ω, firstMeetingNumerator S b φ ε s T ν x ω ^ 2 ∂π) =
      ∫ w, (∫ ω, integrand w ω ∂P) ∂μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_signed_fubini_provider P S b φ ε hε s T hT ν x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
