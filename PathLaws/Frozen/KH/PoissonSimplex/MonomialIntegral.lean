-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Pi
public import PathLaws.Frozen.KH.PoissonSimplex.SimplexMeasure
public import PathLaws.Frozen.KH.PoissonSimplex.MonomialWeight
import PathLaws.KH.Provider.PoissonSimplex.MonomialIntegral

@[expose] public section

open MeasureTheory

namespace PathLaws.Simplex

theorem monomial_integral (k : ℕ) (x y : ℝ) (hxy : x < y)
    (p : Fin (k + 1) → ℕ) :
    Integrable (monomialWeight k x y p) (simplexMeasure k x y) ∧
      (∫ v, monomialWeight k x y p v ∂simplexMeasure k x y) =
        (y - x) ^ ((∑ i : Fin (k + 1), p i) + k) *
          (∏ i : Fin (k + 1), (p i).factorial : ℕ) /
            (((∑ i : Fin (k + 1), p i) + k).factorial : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Simplex.monomial_integral_provider k x y hxy p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Simplex

end
-- FROZEN_ANCHOR_SUFFIX_END
