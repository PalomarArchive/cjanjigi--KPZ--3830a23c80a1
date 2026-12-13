module

public import Mathlib.Probability.Distributions.Gamma

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace PathLaws.Gamma

noncomputable def integerShapeCdf (a : ℕ) (z : ℝ) : ℝ :=
  cdf (gammaMeasure ((a : ℝ) + 1) 1)
    ((a : ℝ) + z * Real.sqrt (2 * (a : ℝ)))

end PathLaws.Gamma

end
