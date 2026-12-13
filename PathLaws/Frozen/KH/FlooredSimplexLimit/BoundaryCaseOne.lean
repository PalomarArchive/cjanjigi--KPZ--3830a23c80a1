-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PathLaws.Frozen.KH.FlooredSimplexLimit.EndpointOffset
public import PathLaws.Frozen.KH.FlooredSimplexLimit.BoundaryCell
public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredDensity
import PathLaws.KH.Provider.FlooredSimplexLimit.BoundaryCaseOne

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

theorem boundary_case_one (k : ℕ) (L : ℝ) (hL : 0 < L)
    (ell : ℕ) (hell : 2 ≤ ell) (hellk : ell ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℤ, |endpointOffset L N m| ≤ 1 →
        ∀ A : Finset (Fin k), A.card = ell → ∀ b : Bool,
          IntegrableOn (flooredDensity k N m) (boundaryCell k L N m A b) ∧
            (∫ v in boundaryCell k L N m A b, flooredDensity k N m v) ≤
              C * (N : ℝ) ^ (-((ell : ℝ) - 1) / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.FlooredSimplex.boundary_case_one_provider k L hL ell hell hellk
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.FlooredSimplex

end
-- FROZEN_ANCHOR_SUFFIX_END
