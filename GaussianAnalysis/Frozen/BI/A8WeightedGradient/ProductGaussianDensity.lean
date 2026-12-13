module

public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GaussianAnalysis

noncomputable def productGaussianDensity {n : ℕ}
    (v : ℝ) (hv : 0 < v) (z : Fin n → ℝ) : ℝ :=
  ∏ j, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j)

end GaussianAnalysis

end
