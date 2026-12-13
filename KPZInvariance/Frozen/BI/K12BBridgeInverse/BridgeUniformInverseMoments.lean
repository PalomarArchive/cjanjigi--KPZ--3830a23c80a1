-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.BridgeInverse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem bridge_uniform_inverse_moments
    (φ : GaussianAnalysis.RealMollifier) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω), GreensCDRP.IsWhiteNoise P W →
      ∀ (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ (s : ℝ) (ν : StandardWienerLaw),
      Measurable (fun a : (ℝ × ℝ) × Ω =>
        bridgePartition b W φ ε s T hT ν a.1.1 a.1.2 a.2) ∧
      ∀ x y : ℝ,
        (∀ᵐ ω ∂P, 0 < bridgePartition b W φ ε s T hT ν x y ω ∧
          bridgePartition b W φ ε s T hT ν x y ω < ⊤) ∧
        Integrable (fun ω =>
          (bridgePartition b W φ ε s T hT ν x y ω).toReal ^ (-p)) P ∧
        (∫ ω, (bridgePartition b W φ ε s T hT ν x y ω).toReal ^ (-p) ∂P) ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.bridge_uniform_inverse_moments_provider φ T hT p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
