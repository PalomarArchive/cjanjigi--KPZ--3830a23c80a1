-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PathLaws.Frozen.KH.FlooredSimplexLimit.BoundaryCell
import PathLaws.KH.Provider.FlooredSimplexLimit.BoundaryCaseFourOneEventuallyEmpty

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

theorem boundary_case_four_one_eventually_empty (L : ℝ) (hL : 0 < L) :
    ∀ᶠ N : ℕ+ in atTop, ∀ m : ℤ, ∀ A : Finset (Fin 1), A.card = 1 →
      boundaryCell 1 L N m A true = ∅ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.FlooredSimplex.boundary_case_four_one_eventually_empty_provider L hL
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.FlooredSimplex

end
-- FROZEN_ANCHOR_SUFFIX_END
