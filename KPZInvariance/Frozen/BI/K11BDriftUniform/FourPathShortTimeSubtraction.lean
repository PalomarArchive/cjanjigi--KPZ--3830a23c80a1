-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.DriftUniform.Subtraction

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPath_short_time_subtraction
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
        (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
        D.growthIntercept = 0 ∧ D.growthRate = 2 ∧
        ∀ (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
          (ℱ : Filtration ℝ≥0
            (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ)))),
          PathLaws.IsBrownianVectorOn ℱ 1 T
            (fun u w => PathLaws.brownianVectorEval u.1 w) μ →
          let H := fun q x => (PathLaws.feynmanKac μ D q x).toReal
          (∀ q : ℝ≥0, q ≤ T →
            Differentiable ℝ (H q) ∧
            ∀ x : EuclideanSpace ℝ (Fin 4),
              (∀ w, Integrable
                (fun u : Iic q => D.potential (x + PathLaws.brownianVectorEval u.1 w))
                (PathLaws.occupationTimeMeasure q)) ∧
              Integrable (PathLaws.feynmanKacWeight D q x) μ ∧
              PathLaws.feynmanKac μ D q x ≠ ∞ ∧ 1 ≤ H q x) ∧
          ∀ q : ℝ≥0, q ≤ T → ∀ x : EuclideanSpace ℝ (Fin 4),
            Integrable (fun z => Real.exp (fourPathTerminalLog φ ε (x + z)))
              (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
            fourPathFreeHeat φ ε q x ≠ ∞ ∧
            ∀ i : Fin 4,
              let K := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
                GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
                  fourPathPotential φ ε (x - WithLp.toLp 2 z)
              let F := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
                K v z * H (q - v.1.toNNReal) (x - WithLp.toLp 2 z)
              let B := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
                K v z * (H (q - v.1.toNNReal) (x - WithLp.toLp 2 z) -
                  H (q - v.1.toNNReal) x)
              (∀ v : Ioi (0 : ℝ), v.1 ≤ (q : ℝ) →
                Integrable (K v) ∧ Integrable (F v) ∧ Integrable (B v) ∧
                fourPathHeatPotential φ ε v x ≠ ∞ ∧
                (∫ z, F v z) = (∫ z, B v z) +
                  H (q - v.1.toNNReal) x *
                    fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
                      (EuclideanSpace.basisFun (Fin 4) ℝ i)) ∧
              IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, F v z)
                {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
              IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, B v z)
                {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
              IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, |F v z|)
                {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
              IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, |B v z|)
                {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
              IntegrableOn (fun v : Ioi (0 : ℝ) =>
                H (q - v.1.toNNReal) x *
                  fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
                    (EuclideanSpace.basisFun (Fin 4) ℝ i))
                {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
              fderiv ℝ (H q) x (EuclideanSpace.basisFun (Fin 4) ℝ i) =
                fderiv ℝ (fun y => (fourPathFreeHeat φ ε q y).toReal) x
                  (EuclideanSpace.basisFun (Fin 4) ℝ i) +
                ∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ (q : ℝ)},
                  (∫ z, F v z) ∂fourPathHeatTimeMeasure :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_short_time_subtraction_provider T hT φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
