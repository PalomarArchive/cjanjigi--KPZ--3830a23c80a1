-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathKernel_continuity (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0) :
    Integrable (fun z => deriv (φ.rescale ε) z ^ 2) ∧
    Integrable (fun z => deriv (deriv (φ.rescale ε)) z ^ 2) ∧
    Continuous (pathKernel φ ε s T) ∧ Continuous (pathKernelDerivative φ ε s T) ∧
    ∀ X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ),
      ‖pathKernel φ ε s T X - pathKernel φ ε s T Y‖ ≤
        Real.sqrt T * Real.sqrt (∫ z, deriv (φ.rescale ε) z ^ 2) * ‖X - Y‖ ∧
      ‖pathKernelDerivative φ ε s T X - pathKernelDerivative φ ε s T Y‖ ≤
        Real.sqrt T * Real.sqrt (∫ z, deriv (deriv (φ.rescale ε)) z ^ 2) * ‖X - Y‖ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathKernel_continuity_provider φ ε s T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
