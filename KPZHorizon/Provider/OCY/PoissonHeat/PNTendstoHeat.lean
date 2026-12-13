module

public import KPZHorizon.OCY.PoissonHeat

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace KPZHorizon

/-- H `lem:moment_bd (i)`, `itm:pNptwise`, KH-E43: pointwise heat-kernel limit. -/
theorem pN_tendsto_heat_provider (s x t y : ℝ) (hst : s < t) :
    Tendsto (fun N : ℕ+ => pN N t y s x) atTop
      (𝓝 (GreensCDRP.heat (t - s) (y - x))) :=
  PoissonHeat.pN_tendsto_heat_impl s x t y hst

end KPZHorizon

end
