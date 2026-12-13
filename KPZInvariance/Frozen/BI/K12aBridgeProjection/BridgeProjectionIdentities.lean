-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.BridgeProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem bridge_projection_identities {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (ν : StandardWienerLaw) (x y : ℝ)
    (K : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) [FiniteDimensional ℝ K]
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ K) :
    let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let k := pathKernel φ ε s T
    let Wb := GaussianAnalysis.basisSeriesRepresentative b W
    let Bm := bridgeNoiseCoordinates Wb K n e
    ∃ (z : Ω → ℝ) (M : Ω → Lp ℝ 2 (volume : Measure (ℝ × ℝ))) (zm : K → ℝ),
      GaussianAnalysis.IsWickMixture P Wb μ k z ∧
      GaussianAnalysis.IsWickVectorMixture P Wb μ k M ∧
      GaussianAnalysis.IsGaussianExponentialMixture μ
        (projectedBridgeKernel φ ε s T K) zm ∧
      HasLaw Bm (stdGaussian K) P ∧
      (∀ q : K, Integrable (fun X =>
        Real.exp (inner ℝ (projectedBridgeKernel φ ε s T K X) q -
          ‖projectedBridgeKernel φ ε s T K X‖ ^ 2 / 2) •
            projectedBridgeKernel φ ε s T K X) μ ∧
        HasGradientAt zm (∫ X,
          Real.exp (inner ℝ (projectedBridgeKernel φ ε s T K X) q -
            ‖projectedBridgeKernel φ ε s T K X‖ ^ 2 / 2) •
              projectedBridgeKernel φ ε s T K X ∂μ) q) ∧
      Integrable z P ∧ MemLp z 2 P ∧
      Integrable M P ∧ MemLp M 2 P ∧
      MemLp (fun ω => zm (Bm ω)) 2 P ∧
      MemLp (fun ω => gradient zm (Bm ω)) 2 P ∧
      P[z | GaussianAnalysis.gaussianCoordinateSigma Wb
        (fun i => (e i : Lp ℝ 2 (volume : Measure (ℝ × ℝ))))] =ᵐ[P] (fun ω => zm (Bm ω)) ∧
      (fun ω => K.starProjection (P[M | GaussianAnalysis.gaussianCoordinateSigma Wb
        (fun i => (e i : Lp ℝ 2 (volume : Measure (ℝ × ℝ))))] ω)) =ᵐ[P]
        (fun ω => ((gradient zm (Bm ω) : K) : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) ∧
      Integrable (fun ω => z ω ^ 2) P ∧
      Integrable (fun ω => zm (Bm ω) ^ 2) P ∧
      Integrable (fun ω => ‖M ω‖ ^ 2) P ∧
      Integrable (fun ω => ‖gradient zm (Bm ω)‖ ^ 2) P ∧
      (∫ ω, zm (Bm ω) ^ 2 ∂P) ≤ ∫ ω, z ω ^ 2 ∂P ∧
      (∫ ω, ‖gradient zm (Bm ω)‖ ^ 2 ∂P) ≤ ∫ ω, ‖M ω‖ ^ 2 ∂P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.bridge_projection_identities_provider P W hW b φ ε s T hT ν x y K n e
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
