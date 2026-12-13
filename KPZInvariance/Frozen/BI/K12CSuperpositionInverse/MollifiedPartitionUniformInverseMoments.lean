-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.SuperpositionInverse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem mollifiedPartition_uniform_inverse_moments
    (φ : GaussianAnalysis.RealMollifier) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ (s : ℝ) (ν : StandardWienerLaw),
      Measurable (fun a : ℝ × Ω => mollifiedPartition S b φ ε s T ν a.1 a.2) ∧
      ∀ x : ℝ,
        (∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x) ∧
        Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal ^ (-p)) P ∧
        (∫ ω, (mollifiedPartition S b φ ε s T ν x ω).toReal ^ (-p) ∂P) ≤
          C * Real.exp (p ^ 2 * |x| / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedPartition_uniform_inverse_moments_provider φ T hT p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
