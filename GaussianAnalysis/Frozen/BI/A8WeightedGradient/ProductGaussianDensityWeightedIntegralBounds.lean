-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.HeatKernel.WeightedGradient
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GaussianAnalysis

theorem productGaussianDensity_weighted_integral_bounds
    (n : ℕ) (A T : ℝ) (hA : 0 ≤ A) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : ℝ) (hv : 0 < v), v ≤ T →
        (Integrable (fun z : Fin n → ℝ =>
          productGaussianDensity v hv z *
            Real.exp (A * ‖WithLp.toLp 1 z‖)) ∧
          (∫ z : Fin n → ℝ,
            productGaussianDensity v hv z *
              Real.exp (A * ‖WithLp.toLp 1 z‖)) ≤ C) ∧
        (∀ i : Fin n,
          (Integrable (fun z : Fin n → ℝ =>
            |productGaussianDensityDeriv v hv i z| *
              Real.exp (A * ‖WithLp.toLp 1 z‖)) ∧
            (∫ z : Fin n → ℝ,
              |productGaussianDensityDeriv v hv i z| *
                Real.exp (A * ‖WithLp.toLp 1 z‖)) ≤
              C / Real.sqrt v) ∧
          (Integrable (fun z : Fin n → ℝ =>
            |productGaussianDensityDeriv v hv i z| *
              ‖WithLp.toLp 1 z‖ *
              Real.exp (A * ‖WithLp.toLp 1 z‖)) ∧
            (∫ z : Fin n → ℝ,
              |productGaussianDensityDeriv v hv i z| *
                ‖WithLp.toLp 1 z‖ *
                Real.exp (A * ‖WithLp.toLp 1 z‖)) ≤ C)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.productGaussianDensity_weighted_integral_bounds_provider n A T hA hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
