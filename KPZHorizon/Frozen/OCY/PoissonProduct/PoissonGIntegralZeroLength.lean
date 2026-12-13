-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.PoissonSimplex.SimplexMeasure
public import Mathlib.MeasureTheory.Integral.Pi
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelSimplex
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonG
import KPZHorizon.Provider.OCY.PoissonProduct.PoissonGIntegralZeroLength

@[expose] public section

open MeasureTheory

namespace KPZHorizon

theorem poisson_g_integral_zero_length (k : ℕ) (n m : ℤ) (hmn : m ≤ n)
    (x : ℝ) (nv : levelSimplex k m n) :
    Integrable (poissonG k m n x x nv) (PathLaws.Simplex.simplexMeasure k x x) ∧
      (∫ yv, poissonG k m n x x nv yv ∂PathLaws.Simplex.simplexMeasure k x x) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.poisson_g_integral_zero_length_provider k n m hmn x nv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
