-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.PoissonSimplex.SimplexMeasure
public import Mathlib.MeasureTheory.Integral.Pi
public import PathLaws.Frozen.KH.PoissonSimplex.Q
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelSimplex
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelGap
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonG
import KPZHorizon.Provider.OCY.PoissonProduct.PoissonGIntegral

@[expose] public section

open MeasureTheory

namespace KPZHorizon

theorem poisson_g_integral (k : ℕ) (hk : 0 < k) (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex k m n) :
    Integrable (poissonG k m n x y nv) (PathLaws.Simplex.simplexMeasure k x y) ∧
      (∫ yv, poissonG k m n x y nv yv ∂PathLaws.Simplex.simplexMeasure k x y) =
        (2 : ℝ) ^ (2 * (n - m).toNat) * ((n - m).toNat.factorial : ℝ) ^ 2 *
            (y - x) ^ k * PathLaws.Poisson.q (n - m) (y - x) ^ 2 /
          (Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
            ((2 * (n - m).toNat + k).factorial : ℝ)) *
          ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k m n nv i) 1 : ℕ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.poisson_g_integral_provider k hk n m hmn y x hxy nv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
