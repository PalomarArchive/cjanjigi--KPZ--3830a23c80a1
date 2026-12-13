-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem hasDerivAt_pathKernel_translate (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (a : ℝ) :
    HasDerivAt (fun b => pathKernel φ ε s T (X + ContinuousMap.const _ b))
      (pathKernelDerivative φ ε s T (X + ContinuousMap.const _ a)) a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.hasDerivAt_pathKernel_translate_provider φ ε s T X a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
