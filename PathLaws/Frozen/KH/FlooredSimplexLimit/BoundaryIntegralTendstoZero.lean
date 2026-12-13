-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.PNat
public import PathLaws.Frozen.KH.FlooredSimplexLimit.EndpointOffset
public import PathLaws.Frozen.KH.FlooredSimplexLimit.BoundarySimplex
public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredDensity
import PathLaws.KH.Provider.FlooredSimplexLimit.BoundaryIntegralTendstoZero

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

theorem boundary_integral_tendsto_zero (k : ℕ) (L : ℝ) (hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1) :
    (∀ N : ℕ+, IntegrableOn (flooredDensity k N (m N))
      (boundarySimplex k L N (m N))) ∧
      Tendsto (fun N : ℕ+ =>
        ∫ v in boundarySimplex k L N (m N), flooredDensity k N (m N) v)
        atTop (nhds 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.FlooredSimplex.boundary_integral_tendsto_zero_provider k L hL m hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.FlooredSimplex

end
-- FROZEN_ANCHOR_SUFFIX_END
