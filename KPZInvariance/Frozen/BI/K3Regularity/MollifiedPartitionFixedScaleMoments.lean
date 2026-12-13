-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.Regularity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem mollifiedPartition_fixed_scale_moments
    (T : ℝ≥0) (hT : 0 < T)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (p : ℝ) (hp : 1 ≤ p) (K : Set ℝ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (s : ℝ) (ν : StandardWienerLaw), ∀ x ∈ K,
      let μ := P.comap (Subtype.val : polymerDomain S b φ ε s T ν x → Ω)
      Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ p) μ ∧
      Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ (-p)) μ ∧
      Integrable (fun ω => |Real.log
        (mollifiedPartition S b φ ε s T ν x ω.1).toReal| ^ p) μ ∧
      (∫⁻ ω, mollifiedPartition S b φ ε s T ν x ω.1 ^ p ∂μ) +
      (∫⁻ ω, mollifiedPartition S b φ ε s T ν x ω.1 ^ (-p) ∂μ) +
      (∫⁻ ω, ENNReal.ofReal |Real.log
        (mollifiedPartition S b φ ε s T ν x ω.1).toReal| ^ p ∂μ) +
      (∫⁻ ω, forcingAbsInsertion S b φ ε s T ν x ω ^ p ∂μ) +
      (∫⁻ ω, slopeAbsInsertion S b φ ε s T ν x ω ^ p ∂μ) ≤ ENNReal.ofReal C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedPartition_fixed_scale_moments_provider T hT φ ε hε p hp K hK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
