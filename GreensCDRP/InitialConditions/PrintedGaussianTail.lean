module

public import GaussianAnalysis.HeatKernel.WeightedGaussianTail

/-! CDRP adapter for the Gaussian tail in `prop:IC` (vii), `eq:musat-2`.
The pure weighted convolution is proved in `GaussianAnalysis`; the amended L11
variance and the printed `a/4` decay remain explicit here. -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The Gaussian tail estimate for CDRP in `prop:IC` (vii), `eq:musat-2`,
with amended L11: the small-variance weighted convolution retains `a/4` decay. -/
theorem lintegral_gaussian_poly_exp_printed_le {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ≥0, 0 < τ →
      (τ : ℝ) ≤ min (1 / 2) (1 / (2 * a)) → ∀ y : ℝ,
      (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 τ (x - y) *
        (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) * Real.exp (-(a * x ^ 2)))) ≤
        ENNReal.ofReal (C * Real.exp (-(a / 4 * y ^ 2))) := by
  exact GaussianAnalysis.lintegral_gaussianPDFReal_poly_exp_le_quarter ha

end GreensCDRP
end
