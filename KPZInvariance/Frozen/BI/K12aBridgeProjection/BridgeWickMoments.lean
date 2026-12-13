-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.BridgeProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem bridge_wick_moments {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (ν : StandardWienerLaw) (x y : ℝ) :
    let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let k := pathKernel φ ε s T
    let Wb := GaussianAnalysis.basisSeriesRepresentative b W
    ∃ (z : Ω → ℝ) (M : Ω → Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
      GaussianAnalysis.IsWickMixture P Wb μ k z ∧
      GaussianAnalysis.IsWickVectorMixture P Wb μ k M ∧
      Measurable z ∧ Measurable M ∧
      (∀ᵐ ω ∂P, 0 < z ω ∧
        0 < bridgePartition b W φ ε s T hT ν x y ω ∧
        bridgePartition b W φ ε s T hT ν x y ω < ⊤ ∧
        ENNReal.ofReal (z ω) = bridgePartition b W φ ε s T hT ν x y ω) ∧
      Integrable z P ∧ MemLp z 2 P ∧
      Integrable M P ∧ MemLp M 2 P ∧
      Integrable (fun ω => z ω ^ 2) P ∧
      Integrable (fun ω => ‖M ω‖ ^ 2) P ∧
      Integrable (fun p => Real.exp (bridgeOverlap φ ε s T p.1 p.2)) (μ.prod μ) ∧
      Integrable (fun p => bridgeOverlap φ ε s T p.1 p.2 *
        Real.exp (bridgeOverlap φ ε s T p.1 p.2)) (μ.prod μ) ∧
      (∫ ω, z ω ∂P) = 1 ∧
      (∫ ω, z ω ^ 2 ∂P) =
        ∫ p, Real.exp (bridgeOverlap φ ε s T p.1 p.2) ∂(μ.prod μ) ∧
      (∫ ω, ‖M ω‖ ^ 2 ∂P) =
        ∫ p, bridgeOverlap φ ε s T p.1 p.2 *
          Real.exp (bridgeOverlap φ ε s T p.1 p.2) ∂(μ.prod μ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.bridge_wick_moments_provider P W hW b φ ε s T hT ν x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
