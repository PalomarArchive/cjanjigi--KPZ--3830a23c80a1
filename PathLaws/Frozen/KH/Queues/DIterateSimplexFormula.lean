-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.Queues.DIterateDomain
public import PathLaws.Frozen.KH.Queues.OrderedSimplex
public import PathLaws.Frozen.KH.Queues.SimplexWeight
public import PathLaws.Frozen.KH.Queues.SimplexIntegrals
public import PathLaws.Frozen.KH.Queues.SimplexIntegral
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PathLaws.Queues.SimplexFormula

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

theorem d_iterate_simplex_formula (β : PositiveTemperature) (n : ℕ) (hn : 1 ≤ n)
    (Y : Fin (n + 1) → PinnedPath) (hdom : d_iterate_domain β n Y)
    (hfin : ∀ y : ℝ, IntegrableOn (simplexWeight β Y) (orderedSimplex n y)) :
    ∃ hI : simplex_integrals β Y, ∀ η : PinnedPath, is_d_iterate β n Y η →
      ∀ y : ℝ, Real.exp (β.1 * η y) = Real.exp (β.1 * Y 0 y) *
        (simplexIntegral β ⟨Y, hI⟩ y / simplexIntegral β ⟨Y, hI⟩ 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.d_iterate_simplex_formula_provider β n hn Y hdom hfin
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end
-- FROZEN_ANCHOR_SUFFIX_END
