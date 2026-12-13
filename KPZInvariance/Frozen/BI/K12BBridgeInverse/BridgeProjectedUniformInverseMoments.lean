-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.BridgeInverse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem bridge_projected_uniform_inverse_moments
    (φ : GaussianAnalysis.RealMollifier) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 →
      ∀ (s : ℝ) (ν : StandardWienerLaw) (x y : ℝ)
        (K : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        [FiniteDimensional ℝ K],
      ∃ zm : K → ℝ,
        GaussianAnalysis.IsGaussianExponentialMixture
          (PathLaws.brownianBridgeLaw hT x y ν.1 :
            Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
          (projectedBridgeKernel φ ε s T K) zm ∧
        (∀ q, 0 < zm q) ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) zm ∧
        ConvexOn ℝ univ (fun q => Real.log (zm q)) ∧
        Integrable (fun q => zm q ^ (-p)) (stdGaussian K) ∧
        (∫ q, zm q ^ (-p) ∂stdGaussian K) ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.bridge_projected_uniform_inverse_moments_provider φ T hT p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
