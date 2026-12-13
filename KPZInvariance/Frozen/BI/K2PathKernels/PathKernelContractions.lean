-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathKernel_contractions (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    IntervalIntegrable (fun v => φ.covariance ε (Y.IccExtend T.2 v - X.IccExtend T.2 v))
      volume 0 T ∧
    IntervalIntegrable (fun v => deriv (φ.covariance ε)
      (Y.IccExtend T.2 v - X.IccExtend T.2 v)) volume 0 T ∧
    inner ℝ (pathKernel φ ε s T X) (pathKernel φ ε s T Y) =
      ∫ v in (0 : ℝ)..(T : ℝ), φ.covariance ε (Y.IccExtend T.2 v - X.IccExtend T.2 v) ∧
    inner ℝ (pathKernelDerivative φ ε s T X) (pathKernel φ ε s T Y) =
      -(∫ v in (0 : ℝ)..(T : ℝ), deriv (φ.covariance ε)
        (Y.IccExtend T.2 v - X.IccExtend T.2 v)) ∧
    ‖pathKernel φ ε s T X‖ ^ 2 = (T : ℝ) * φ.covariance ε 0 ∧
    inner ℝ (pathKernelDerivative φ ε s T X) (pathKernel φ ε s T X) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathKernel_contractions_provider φ ε s T X Y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
