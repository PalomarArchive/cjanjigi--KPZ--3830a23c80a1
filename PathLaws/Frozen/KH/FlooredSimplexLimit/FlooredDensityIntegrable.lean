-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.PNat
public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredDensity
import PathLaws.KH.Provider.FlooredSimplexLimit.FlooredDensityIntegrable

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

theorem floored_density_integrable (k : ℕ) (N : ℕ+) (m : ℤ) :
    Integrable (flooredDensity k N m) volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.FlooredSimplex.floored_density_integrable_provider k N m
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.FlooredSimplex

end
-- FROZEN_ANCHOR_SUFFIX_END
