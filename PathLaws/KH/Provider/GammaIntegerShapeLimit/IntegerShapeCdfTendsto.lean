module

public import PathLaws.Gamma.IntegerShapeLimit

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace PathLaws.Gamma

/-- H `gammaexp` and `int3c`, KH-E44: the integer Gamma CDF limit at moving thresholds. -/
theorem integerShapeCdf_tendsto_provider (a : ℕ → ℕ) (z : ℕ → ℝ) (z₀ : ℝ)
    (ha : Tendsto a atTop atTop) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n : ℕ => integerShapeCdf (a n) (z n)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (Real.sqrt 2 * z₀))) :=
  integerShapeCdf_tendsto_impl a z z₀ ha hz

end PathLaws.Gamma

end
