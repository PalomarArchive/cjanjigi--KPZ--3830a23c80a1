-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacRegularity.Markov

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_markov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (s q : ℝ≥0) (hsq : s + q ≤ T) (x : EuclideanSpace ℝ ι) :
    feynmanKac μ D (s + q) x ≠ ∞ ∧
    (∀ y, feynmanKac μ D q y ≠ ∞) ∧
    (∀ w, Integrable (fun u : Iic s => D.potential (x + brownianVectorEval u.1 w))
      (occupationTimeMeasure s)) ∧
    Integrable (fun w =>
      Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.1 w)
        ∂occupationTimeMeasure s) *
      (feynmanKac μ D q (x + brownianVectorEval s w)).toReal) μ ∧
    (feynmanKac μ D (s + q) x).toReal =
      ∫ w, Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.1 w)
        ∂occupationTimeMeasure s) *
        (feynmanKac μ D q (x + brownianVectorEval s w)).toReal ∂μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_markov_provider μ ℱ T D hB s q hsq x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
