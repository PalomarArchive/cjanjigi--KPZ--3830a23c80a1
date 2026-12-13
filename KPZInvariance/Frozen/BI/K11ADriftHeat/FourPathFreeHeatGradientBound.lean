-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.DriftHeat

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPath_free_heat_gradient_bound
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∀ q : ℝ≥0, q ≤ T →
        (∀ y : EuclideanSpace ℝ (Fin 4),
          Integrable (fun z => Real.exp (fourPathTerminalLog φ ε (y + z)))
            (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)))) ∧
        (∀ y : EuclideanSpace ℝ (Fin 4),
          0 < fourPathFreeHeat φ ε q y ∧ fourPathFreeHeat φ ε q y ≠ ∞ ∧
          (fourPathFreeHeat φ ε q y).toReal =
            ∫ z, Real.exp (fourPathTerminalLog φ ε (y + z))
              ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
        Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 4) =>
          (fourPathFreeHeat φ ε q y).toReal) ∧
        ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
          Integrable (fun z => Real.exp (fourPathTerminalLog φ ε (x + z)) *
            fderiv ℝ (fourPathTerminalLog φ ε) (x + z)
              (EuclideanSpace.basisFun (Fin 4) ℝ i))
            (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) =>
            (fourPathFreeHeat φ ε q y).toReal) x
                (EuclideanSpace.basisFun (Fin 4) ℝ i) =
            ∫ z, Real.exp (fourPathTerminalLog φ ε (x + z)) *
              fderiv ℝ (fourPathTerminalLog φ ε) (x + z)
                (EuclideanSpace.basisFun (Fin 4) ℝ i)
              ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
          |fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) =>
            (fourPathFreeHeat φ ε q y).toReal) x
                (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤
            C * Real.exp (2 * ∑ j : Fin 4, |x j|) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_free_heat_gradient_bound_provider T hT φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
