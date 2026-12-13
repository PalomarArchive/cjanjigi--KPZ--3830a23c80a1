-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacRegularity.Markov

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_condExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (s : ℝ≥0) (hs : s ≤ T) (x : EuclideanSpace ℝ ι) :
    Integrable (feynmanKacWeight D T x) μ ∧
    (∀ y, feynmanKac μ D (T - s) y ≠ ∞) ∧
    (∀ w, Integrable (fun u : Iic s => D.potential (x + brownianVectorEval u.1 w))
      (occupationTimeMeasure s)) ∧
    Integrable (fun w =>
      Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.1 w)
        ∂occupationTimeMeasure s) *
      (feynmanKac μ D (T - s) (x + brownianVectorEval s w)).toReal) μ ∧
    μ[feynmanKacWeight D T x | ℱ s] =ᵐ[μ]
      fun w => Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.1 w)
        ∂occupationTimeMeasure s) *
        (feynmanKac μ D (T - s) (x + brownianVectorEval s w)).toReal :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_condExp_provider μ ℱ T D hB s hs x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
