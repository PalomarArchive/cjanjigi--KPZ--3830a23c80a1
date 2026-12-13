-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.BridgeProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem two_bridge_overlap_moments (φ : GaussianAnalysis.RealMollifier)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (α : ℝ≥0)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (ν : StandardWienerLaw) (x y : ℝ) :
    let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    Integrable (fun p => Real.exp ((α : ℝ) * bridgeOverlap φ ε s T p.1 p.2))
      (μ.prod μ) ∧
    (∫ p, Real.exp ((α : ℝ) * bridgeOverlap φ ε s T p.1 p.2) ∂(μ.prod μ)) ≤
      Real.sqrt 2 * PathLaws.occupationExponentialBound (T / 2) (2 * α) ∧
    Integrable (fun p => bridgeOverlap φ ε s T p.1 p.2 *
      Real.exp (bridgeOverlap φ ε s T p.1 p.2)) (μ.prod μ) ∧
    (∫ p, bridgeOverlap φ ε s T p.1 p.2 *
      Real.exp (bridgeOverlap φ ε s T p.1 p.2) ∂(μ.prod μ)) ≤
      Real.sqrt 2 * PathLaws.occupationExponentialBound (T / 2) 4 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.two_bridge_overlap_moments_provider φ T hT α ε s ν x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
