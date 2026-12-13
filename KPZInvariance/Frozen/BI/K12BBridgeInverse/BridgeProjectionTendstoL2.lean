-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.BridgeInverse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem bridge_projection_tendsto_L2
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (ν : StandardWienerLaw) (x y : ℝ) :
    let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let Wb := GaussianAnalysis.basisSeriesRepresentative b W
    ∃ (z : Ω → ℝ) (zm : ℕ → Ω → ℝ),
      GaussianAnalysis.IsWickMixture P Wb μ (pathKernel φ ε s T) z ∧
      (∀ m, GaussianAnalysis.IsWickMixture P Wb μ
        (fun X => ((projectedBridgeKernel φ ε s T (bridgeBasisSubspace b m) X :
          bridgeBasisSubspace b m) : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) (zm m)) ∧
      Measurable z ∧ (∀ m, Measurable (zm m)) ∧
      (∀ᵐ ω ∂P, 0 < z ω ∧
        0 < bridgePartition b W φ ε s T hT ν x y ω ∧
        bridgePartition b W φ ε s T hT ν x y ω < ⊤ ∧
        ENNReal.ofReal (z ω) = bridgePartition b W φ ε s T hT ν x y ω) ∧
      (∀ m, ∀ᵐ ω ∂P, 0 < zm m ω) ∧
      MemLp z 2 P ∧ (∀ m, MemLp (zm m) 2 P) ∧
      (∀ m, Integrable (fun ω => (zm m ω - z ω) ^ 2) P) ∧
      Tendsto (fun m => ∫ ω, (zm m ω - z ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∃ q : ℕ → ℕ, StrictMono q ∧
        ∀ᵐ ω ∂P, Tendsto (fun n => zm (q n) ω) atTop (𝓝 (z ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.bridge_projection_tendsto_L2_provider P W hW b φ ε s T hT ν x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
