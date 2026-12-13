-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.PNat
public import PathLaws.Frozen.KH.FlooredSimplexLimit.EndpointOffset
public import PathLaws.Frozen.KH.FlooredSimplexLimit.InteriorSimplex
public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredDensity
public import PathLaws.Frozen.KH.FlooredSimplexLimit.LimitDensity
import PathLaws.KH.Provider.FlooredSimplexLimit.InteriorDensityLe

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

theorem interior_density_le (k : ℕ) (L : ℝ) (hL : 0 < L)
    (N : ℕ+) (m : ℤ) (hm : |endpointOffset L N m| ≤ 1) :
    ∀ v : Fin k → ℝ,
      (interiorSimplex k L N).indicator (flooredDensity k N m) v ≤
        Real.sqrt 2 ^ (k + 1) * limitDensity k L v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.FlooredSimplex.interior_density_le_provider k L hL N m hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.FlooredSimplex

end
-- FROZEN_ANCHOR_SUFFIX_END
