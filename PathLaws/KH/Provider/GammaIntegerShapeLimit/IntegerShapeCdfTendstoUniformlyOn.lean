module

public import PathLaws.Gamma.IntegerShapeLimit

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace PathLaws.Gamma

/-- H `gammaexp`, KH-E44: compact-uniform convergence of the integer Gamma CDF. -/
theorem integerShapeCdf_tendstoUniformlyOn_provider (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn integerShapeCdf
      (fun z : ℝ => cdf (gaussianReal 0 1) (Real.sqrt 2 * z)) atTop K :=
  integerShapeCdf_tendstoUniformlyOn_impl K hK

end PathLaws.Gamma

end
