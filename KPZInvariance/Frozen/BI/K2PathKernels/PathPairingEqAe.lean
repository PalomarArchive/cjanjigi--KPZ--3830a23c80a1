-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem path_pairing_eq_ae {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T X) =ᵐ[P]
      S.W (pathKernel φ ε s T X) ∧
    GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernelDerivative φ ε s T X) =ᵐ[P]
      S.W (pathKernelDerivative φ ε s T X) ∧
    pathWickWeight b S.W φ ε s T X =ᵐ[P]
      GaussianAnalysis.wickExp S.W (pathKernel φ ε s T X) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.path_pairing_eq_ae_provider P S b φ ε s T X
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
