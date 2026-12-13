-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.PoissonSimplex.SimplexMeasure
public import Mathlib.MeasureTheory.Integral.Pi
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelSimplex
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonG
import KPZHorizon.Provider.OCY.PoissonProduct.PoissonGIntegralZeroOrder

@[expose] public section

open MeasureTheory

namespace KPZHorizon

theorem poisson_g_integral_zero_order (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex 0 m n) :
    Integrable (poissonG 0 m n x y nv) (PathLaws.Simplex.simplexMeasure 0 x y) ∧
      (∫ yv, poissonG 0 m n x y nv yv ∂PathLaws.Simplex.simplexMeasure 0 x y) =
        Real.exp (-2 * (y - x)) * (2 : ℝ) ^ (2 * (n - m).toNat) *
            (y - x) ^ (2 * (n - m).toNat) /
          (Real.sqrt Real.pi * ((2 * (n - m).toNat).factorial : ℝ) *
            Real.sqrt (max (n - m).toNat 1 : ℕ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.poisson_g_integral_zero_order_provider n m hmn y x hxy nv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
