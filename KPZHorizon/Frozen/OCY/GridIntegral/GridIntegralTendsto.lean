-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.PNat
public import KPZHorizon.Frozen.OCY.GridIntegral.GridDensity
public import PathLaws.Frozen.KH.FlooredSimplexLimit.LimitDensity
import KPZHorizon.Provider.OCY.GridIntegral.GridIntegralTendsto

@[expose] public section

open MeasureTheory Filter

namespace KPZHorizon

theorem grid_integral_tendsto (k : ℕ) (hk : 0 < k) (s t : ℝ) (hst : s < t) :
    (∀ N : ℕ+, Integrable (gridDensity k N s t) volume) ∧
      Integrable (PathLaws.FlooredSimplex.limitDensity k (t - s)) volume ∧
      Tendsto (fun N : ℕ+ => ∫ v, gridDensity k N s t v) atTop
        (nhds (∫ v, PathLaws.FlooredSimplex.limitDensity k (t - s) v)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.grid_integral_tendsto_provider k hk s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
