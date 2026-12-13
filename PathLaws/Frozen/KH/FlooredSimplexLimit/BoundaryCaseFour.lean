-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PathLaws.Frozen.KH.FlooredSimplexLimit.EndpointOffset
public import PathLaws.Frozen.KH.FlooredSimplexLimit.BoundaryCell
public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredDensity
import PathLaws.KH.Provider.FlooredSimplexLimit.BoundaryCaseFour

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

theorem boundary_case_four (k : ℕ) (hk : 2 ≤ k) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℤ, |endpointOffset L N m| ≤ 1 →
        ∀ A : Finset (Fin k), A.card = 1 →
          IntegrableOn (flooredDensity k N m) (boundaryCell k L N m A true) ∧
            (∫ v in boundaryCell k L N m A true, flooredDensity k N m v) ≤
              C / Real.sqrt (N : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.FlooredSimplex.boundary_case_four_provider k hk L hL
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.FlooredSimplex

end
-- FROZEN_ANCHOR_SUFFIX_END
