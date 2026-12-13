-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.PNat
public import PathLaws.Frozen.KH.FlooredSimplexLimit.EndpointOffset
public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredDensity
public import PathLaws.Frozen.KH.FlooredSimplexLimit.LimitDensity
import PathLaws.KH.Provider.FlooredSimplexLimit.FlooredSimplexIntegralTendsto

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

theorem floored_simplex_integral_tendsto (k : ℕ) (L : ℝ) (hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1) :
    (∀ N : ℕ+, Integrable (flooredDensity k N (m N)) volume) ∧
      Integrable (limitDensity k L) volume ∧
      Tendsto (fun N : ℕ+ => ∫ v, flooredDensity k N (m N) v)
        atTop (nhds (∫ v, limitDensity k L v)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.FlooredSimplex.floored_simplex_integral_tendsto_provider k L hL m hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.FlooredSimplex

end
-- FROZEN_ANCHOR_SUFFIX_END
