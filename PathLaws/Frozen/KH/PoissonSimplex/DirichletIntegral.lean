-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import PathLaws.Frozen.KH.PoissonSimplex.SimplexMeasure
public import PathLaws.Frozen.KH.PoissonSimplex.DirichletWeight
import PathLaws.KH.Provider.PoissonSimplex.DirichletIntegral

@[expose] public section

open MeasureTheory

namespace PathLaws.Simplex

theorem dirichlet_integral (k : ℕ) (x y : ℝ) (hxy : x < y)
    (a : Fin (k + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    Integrable (dirichletWeight k x y a) (simplexMeasure k x y) ∧
      (∫ v, dirichletWeight k x y a v ∂simplexMeasure k x y) =
        (y - x) ^ ((∑ i : Fin (k + 1), a i) - 1) *
          (∏ i : Fin (k + 1), Real.Gamma (a i)) /
            Real.Gamma (∑ i : Fin (k + 1), a i) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Simplex.dirichlet_integral_provider k x y hxy a ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Simplex

end
-- FROZEN_ANCHOR_SUFFIX_END
