-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.PNat
public import PathLaws.Frozen.KH.FlooredSimplexLimit.BoundaryCell
import PathLaws.KH.Provider.FlooredSimplexLimit.AllSmallCellEventuallyEmpty

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

theorem all_small_cell_eventually_empty (k : ℕ) (L : ℝ) (hL : 0 < L) :
    ∀ᶠ N : ℕ+ in atTop, ∀ m : ℤ,
      boundaryCell k L N m Finset.univ true = ∅ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.FlooredSimplex.all_small_cell_eventually_empty_provider k L hL
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.FlooredSimplex

end
-- FROZEN_ANCHOR_SUFFIX_END
