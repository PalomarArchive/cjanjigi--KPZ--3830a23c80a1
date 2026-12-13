-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.BridgeProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem bridge_projected_uniform_moments (φ : GaussianAnalysis.RealMollifier)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    ∃ C2 Cgrad : ℝ, 0 < C2 ∧ 0 ≤ Cgrad ∧
      ∀ (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ (s : ℝ) (ν : StandardWienerLaw)
        (x y : ℝ) (K : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        [FiniteDimensional ℝ K],
      ∃ zm : K → ℝ,
        GaussianAnalysis.IsGaussianExponentialMixture
          (PathLaws.brownianBridgeLaw hT x y ν.1 : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
          (projectedBridgeKernel φ ε s T K) zm ∧
        (∀ q, 0 < zm q) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) zm ∧
        Integrable zm (stdGaussian K) ∧ MemLp zm 2 (stdGaussian K) ∧
        MemLp (gradient zm) 2 (stdGaussian K) ∧
        Integrable (fun q => zm q ^ 2) (stdGaussian K) ∧
        Integrable (fun q => ‖gradient zm q‖ ^ 2) (stdGaussian K) ∧
        (∫ q, zm q ∂stdGaussian K) = 1 ∧
        (∫ q, zm q ^ 2 ∂stdGaussian K) ≤ C2 ∧
        (∫ q, ‖gradient zm q‖ ^ 2 ∂stdGaussian K) ≤ Cgrad :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.bridge_projected_uniform_moments_provider φ T hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
