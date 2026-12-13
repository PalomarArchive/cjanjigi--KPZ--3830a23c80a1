-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.SuperpositionInverse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem bridge_inverse_initial_moment
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (hε : ε.1 ≤ 1) (s : ℝ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (ν : StandardWienerLaw) (p : ℝ) (hp : 0 < p) (x y : ℝ) :
    (∀ᵐ ω ∂P, 0 < bridgePartition b S.W φ ε s T hT ν x y ω ∧
      bridgePartition b S.W φ ε s T hT ν x y ω < ⊤) ∧
    Integrable (fun ω =>
      (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p)) P ∧
    Integrable (fun ω => Real.exp (-p * mollifiedHeight φ ε (S.B ω) y)) P ∧
    Integrable (fun ω =>
      (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) *
        Real.exp (-p * mollifiedHeight φ ε (S.B ω) y)) P ∧
    (∫ ω, (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) *
      Real.exp (-p * mollifiedHeight φ ε (S.B ω) y) ∂P) =
      (∫ ω, (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) ∂P) *
        (∫ ω, Real.exp (-p * mollifiedHeight φ ε (S.B ω) y) ∂P) ∧
    (∫ ω, (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) *
      Real.exp (-p * mollifiedHeight φ ε (S.B ω) y) ∂P) ≤
      (∫ ω, (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) ∂P) *
        Real.exp (p ^ 2 * |y| / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.bridge_inverse_initial_moment_provider P S b φ ε hε s T hT ν p hp x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
