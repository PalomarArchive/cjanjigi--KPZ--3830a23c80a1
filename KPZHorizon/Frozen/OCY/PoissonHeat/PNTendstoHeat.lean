-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.OCY.PoissonHeat.PN
public import GreensCDRP.Frozen.Assumptions.HeatKernel
import KPZHorizon.Provider.OCY.PoissonHeat.PNTendstoHeat

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace KPZHorizon

theorem pN_tendsto_heat (s x t y : ℝ) (hst : s < t) :
    Tendsto (fun N : ℕ+ => pN N t y s x) atTop
      (𝓝 (GreensCDRP.heat (t - s) (y - x))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.pN_tendsto_heat_provider s x t y hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
