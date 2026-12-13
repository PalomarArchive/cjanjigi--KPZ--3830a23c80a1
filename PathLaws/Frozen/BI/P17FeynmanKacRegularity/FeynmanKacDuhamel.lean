-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacRegularity.Duhamel

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_duhamel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ ι) :
    (∀ r : ℝ≥0, r ≤ q → ∀ y, feynmanKac μ D r y ≠ ∞) ∧
    Integrable (fun z => Real.exp (D.terminalLog (x + z)))
      (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) ∧
    (∀ v : Iic q, Integrable (fun z =>
      D.potential (x + z) * (feynmanKac μ D (q - v.1) (x + z)).toReal)
      (multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))) ∧
    Integrable (fun v : Iic q => ∫ z,
      D.potential (x + z) * (feynmanKac μ D (q - v.1) (x + z)).toReal
        ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))
      (occupationTimeMeasure q) ∧
    (feynmanKac μ D q x).toReal =
      (∫ z, Real.exp (D.terminalLog (x + z))
        ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) +
      ∫ v : Iic q, (∫ z,
        D.potential (x + z) * (feynmanKac μ D (q - v.1) (x + z)).toReal
          ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))
        ∂occupationTimeMeasure q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_duhamel_provider μ ℱ T D hB q hq x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
