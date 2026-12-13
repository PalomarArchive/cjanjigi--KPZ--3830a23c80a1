module

public import GaussianAnalysis.Frozen.BI.A8WeightedGradient.ProductGaussianDensity

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GaussianAnalysis

noncomputable def productGaussianDensityDeriv {n : ℕ}
    (v : ℝ) (hv : 0 < v) (i : Fin n) (z : Fin n → ℝ) : ℝ :=
  -(z i) / v * productGaussianDensity v hv z

end GaussianAnalysis

end
