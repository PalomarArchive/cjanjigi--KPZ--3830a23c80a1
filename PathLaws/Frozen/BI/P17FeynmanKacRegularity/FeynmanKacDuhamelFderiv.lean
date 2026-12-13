-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacRegularity.DuhamelDerivative

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_duhamel_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ ι) (i : ι) :
    (∀ r : ℝ≥0, r ≤ q → ∀ y, feynmanKac μ D r y ≠ ∞) ∧
    Integrable (fun z => Real.exp (D.terminalLog (x + z)) *
      fderiv ℝ D.terminalLog (x + z) (EuclideanSpace.basisFun ι ℝ i))
      (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) ∧
    (∀ v : Iic q, 0 < v.1 → Integrable (fun z : EuclideanSpace ℝ ι =>
      (z i / (v.1 : ℝ)) * D.potential (x + z) *
        (feynmanKac μ D (q - v.1) (x + z)).toReal)
      (multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))) ∧
    Integrable (fun v : Iic q => ∫ z : EuclideanSpace ℝ ι,
      (z i / (v.1 : ℝ)) * D.potential (x + z) *
        (feynmanKac μ D (q - v.1) (x + z)).toReal
        ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))
      ((occupationTimeMeasure q).restrict {v : Iic q | 0 < v.1}) ∧
    fderiv ℝ (fun y => (feynmanKac μ D q y).toReal) x (EuclideanSpace.basisFun ι ℝ i) =
      (∫ z, Real.exp (D.terminalLog (x + z)) *
        fderiv ℝ D.terminalLog (x + z) (EuclideanSpace.basisFun ι ℝ i)
        ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) +
      ∫ v : Iic q in {v | 0 < v.1}, (∫ z : EuclideanSpace ℝ ι,
        (z i / (v.1 : ℝ)) * D.potential (x + z) *
          (feynmanKac μ D (q - v.1) (x + z)).toReal
          ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))
        ∂occupationTimeMeasure q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_duhamel_fderiv_provider μ ℱ T D hB q hq x i
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
