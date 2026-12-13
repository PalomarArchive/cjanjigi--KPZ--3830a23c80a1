-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacRegularity.SpatialDerivatives

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_spatial_derivatives {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x v z : EuclideanSpace ℝ ι) :
    (∀ y, feynmanKac μ D q y ≠ ∞) ∧
    ContDiff ℝ 2 (fun y => (feynmanKac μ D q y).toReal) ∧
    (∀ w, Integrable
      (fun u : Iic q => fderiv ℝ D.potential (x + brownianVectorEval u.1 w) v)
      (occupationTimeMeasure q)) ∧
    (∀ w, Integrable
      (fun u : Iic q => fderiv ℝ D.potential (x + brownianVectorEval u.1 w) z)
      (occupationTimeMeasure q)) ∧
    (∀ w, Integrable (fun u : Iic q =>
      fderiv ℝ (fderiv ℝ D.potential) (x + brownianVectorEval u.1 w) v z)
      (occupationTimeMeasure q)) ∧
    Integrable (fun w => feynmanKacWeight D q x w *
      ((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.1 w) v
        ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) v)) μ ∧
    fderiv ℝ (fun y => (feynmanKac μ D q y).toReal) x v =
      ∫ w, feynmanKacWeight D q x w *
        ((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.1 w) v
          ∂occupationTimeMeasure q) +
          fderiv ℝ D.terminalLog (x + brownianVectorEval q w) v) ∂μ ∧
    Integrable (fun w => feynmanKacWeight D q x w *
      (((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.1 w) v
          ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) v) *
        ((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.1 w) z
          ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) z) +
        (∫ u : Iic q, fderiv ℝ (fderiv ℝ D.potential)
          (x + brownianVectorEval u.1 w) v z ∂occupationTimeMeasure q) +
        fderiv ℝ (fderiv ℝ D.terminalLog) (x + brownianVectorEval q w) v z)) μ ∧
    fderiv ℝ (fderiv ℝ (fun y => (feynmanKac μ D q y).toReal)) x v z =
      ∫ w, feynmanKacWeight D q x w *
        (((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.1 w) v
            ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) v) *
          ((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.1 w) z
            ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) z) +
          (∫ u : Iic q, fderiv ℝ (fderiv ℝ D.potential)
            (x + brownianVectorEval u.1 w) v z ∂occupationTimeMeasure q) +
          fderiv ℝ (fderiv ℝ D.terminalLog) (x + brownianVectorEval q w) v z) ∂μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_spatial_derivatives_provider μ ℱ T D hB q hq x v z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
