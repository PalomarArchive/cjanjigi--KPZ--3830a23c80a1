-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.DriftHeat

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPath_potential_heat_bounds
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∀ (v : ℝ) (hv : 0 < v), v ≤ T → ∀ x : EuclideanSpace ℝ (Fin 4),
        Integrable (fun z : Fin 4 → ℝ =>
          GaussianAnalysis.productGaussianDensity (4 * v) (by positivity) z *
            fourPathPotential φ ε (x + WithLp.toLp 2 z)) ∧
        (∫ z : Fin 4 → ℝ,
          GaussianAnalysis.productGaussianDensity (4 * v) (by positivity) z *
            fourPathPotential φ ε (x + WithLp.toLp 2 z)) ≤
          C * min (1 / Real.sqrt v) (ε : ℝ)⁻¹ ∧
        ∀ i : Fin 4,
          Integrable (fun z : Fin 4 → ℝ =>
            |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
              Real.exp (2 * ∑ j : Fin 4, |z j|) *
              fourPathPotential φ ε (x + WithLp.toLp 2 z)) ∧
          (∫ z : Fin 4 → ℝ,
            |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
              Real.exp (2 * ∑ j : Fin 4, |z j|) *
              fourPathPotential φ ε (x + WithLp.toLp 2 z)) ≤
            (C / Real.sqrt v) * min (1 / Real.sqrt v) (ε : ℝ)⁻¹ ∧
          Integrable (fun z : Fin 4 → ℝ =>
            |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
              (∑ j : Fin 4, |z j|) * Real.exp (2 * ∑ j : Fin 4, |z j|) *
              fourPathPotential φ ε (x + WithLp.toLp 2 z)) ∧
          (∫ z : Fin 4 → ℝ,
            |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
              (∑ j : Fin 4, |z j|) * Real.exp (2 * ∑ j : Fin 4, |z j|) *
              fourPathPotential φ ε (x + WithLp.toLp 2 z)) ≤
            C * min (1 / Real.sqrt v) (ε : ℝ)⁻¹ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_potential_heat_bounds_provider T hT φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
