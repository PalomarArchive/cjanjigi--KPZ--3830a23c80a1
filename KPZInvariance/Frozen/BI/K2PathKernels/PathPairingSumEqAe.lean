-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem path_pairing_sum_eq_ae {Ω ι A : Type*} [MeasurableSpace Ω] [Encodable ι]
    [MeasurableSpace A] (P : Measure Ω) (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (μ : Measure A) [SFinite μ] (n : ℕ)
    (X : A → Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hX : ∀ i, Measurable (fun a => X a i)) :
    (∀ᵐ z ∂μ.prod P,
      GaussianAnalysis.basisSeriesRepresentative b S.W
        (∑ i, pathKernel φ ε s T (X z.1 i)) z.2 =
        ∑ i, GaussianAnalysis.basisSeriesRepresentative b S.W
          (pathKernel φ ε s T (X z.1 i)) z.2) ∧
    (∀ᵐ ω ∂P, ∀ᵐ a ∂μ,
      GaussianAnalysis.basisSeriesRepresentative b S.W
        (∑ i, pathKernel φ ε s T (X a i)) ω =
        ∑ i, GaussianAnalysis.basisSeriesRepresentative b S.W
          (pathKernel φ ε s T (X a i)) ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.path_pairing_sum_eq_ae_provider P S b φ ε s T μ n X hX
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
