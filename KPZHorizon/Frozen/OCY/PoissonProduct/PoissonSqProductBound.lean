-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.PoissonSimplex.OrderedSimplex
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelSimplex
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonSqProduct
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonG
import KPZHorizon.Provider.OCY.PoissonProduct.PoissonSqProductBound

@[expose] public section


namespace KPZHorizon

theorem poisson_sq_product_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∀ n m : ℤ, m ≤ n → ∀ y x : ℝ, x < y →
        ∀ nv : levelSimplex k m n, ∀ yv : PathLaws.Simplex.orderedSimplex k x y,
          poissonSqProduct k m n x y nv yv ≤ C ^ k * poissonG k m n x y nv yv :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.poisson_sq_product_bound_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
