-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathKernel_coe (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (pathKernel φ ε s T X : ℝ × ℝ → ℝ) =ᵐ[volume]
      frozenPathFunction s T (φ.rescale ε) X ∧
    (pathKernelDerivative φ ε s T X : ℝ × ℝ → ℝ) =ᵐ[volume]
      frozenPathFunction s T (deriv (φ.rescale ε)) X :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathKernel_coe_provider φ ε s T X
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
