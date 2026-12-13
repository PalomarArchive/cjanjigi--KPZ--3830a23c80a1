-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathWeight_joint {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0) :
    Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T z.1) z.2) ∧
    Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T z.1) z.2) ∧
    Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      pathWickWeight b S.W φ ε s T z.1 z.2) ∧
    Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      pathWeight S b φ ε s T z.1 z.2) ∧
    ∀ (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (ω : Ω),
      0 < pathWickWeight b S.W φ ε s T X ω ∧ 0 < pathWeight S b φ ε s T X ω ∧
      pathWickWeight b S.W φ ε s T X ω = Real.exp
        (GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T X) ω -
          (T : ℝ) * φ.covariance ε 0 / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathWeight_joint_provider P S b φ ε s T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
