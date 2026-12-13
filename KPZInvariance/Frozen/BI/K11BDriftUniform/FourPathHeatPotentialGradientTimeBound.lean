-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.DriftUniform.HeatPotential

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPath_heat_potential_gradient_time_bound
    (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      (∀ (v : Ioi (0 : ℝ)) (x : EuclideanSpace ℝ (Fin 4)),
        Integrable (fun z : Fin 4 → ℝ =>
          GaussianAnalysis.productGaussianDensity v.1 v.2 z *
            fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
        fourPathHeatPotential φ ε v x ≠ ∞ ∧
        (fourPathHeatPotential φ ε v x).toReal =
          ∫ z : Fin 4 → ℝ,
            GaussianAnalysis.productGaussianDensity v.1 v.2 z *
              fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
      (∀ v : Ioi (0 : ℝ), Differentiable ℝ
        (fun x => (fourPathHeatPotential φ ε v x).toReal)) ∧
      (∀ (v : Ioi (0 : ℝ)) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
        Integrable (fun z : Fin 4 → ℝ =>
          GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
            fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
        fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
            (EuclideanSpace.basisFun (Fin 4) ℝ i) =
          ∫ z : Fin 4 → ℝ,
            GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
              fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
        Integrable (fun v : Ioi (0 : ℝ) =>
          |fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
            (EuclideanSpace.basisFun (Fin 4) ℝ i)|) fourPathHeatTimeMeasure ∧
        (∫ v : Ioi (0 : ℝ),
          |fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
            (EuclideanSpace.basisFun (Fin 4) ℝ i)| ∂fourPathHeatTimeMeasure) ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_heat_potential_gradient_time_bound_provider φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
