-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.PoissonSimplex.Q
public import PathLaws.Frozen.KH.PoissonSimplex.OrderedSimplex
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelSimplex
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonSqProduct
import KPZHorizon.Provider.OCY.PoissonProduct.PoissonSqProductZeroOrder

@[expose] public section


namespace KPZHorizon

theorem poisson_sq_product_zero_order (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex 0 m n)
    (yv : PathLaws.Simplex.orderedSimplex 0 x y) :
    poissonSqProduct 0 m n x y nv yv = PathLaws.Poisson.q (n - m) (y - x) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.poisson_sq_product_zero_order_provider n m hmn y x hxy nv yv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
