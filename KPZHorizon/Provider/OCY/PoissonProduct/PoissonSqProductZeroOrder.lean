module

public import KPZHorizon.OCY.PoissonProduct

@[expose] public section

open MeasureTheory

namespace KPZHorizon

/-- H `lem:q2prod` and `eq:Dir_int`: the degenerate simplex case. -/
theorem poisson_sq_product_zero_order_provider (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex 0 m n)
    (yv : PathLaws.Simplex.orderedSimplex 0 x y) :
    poissonSqProduct 0 m n x y nv yv = PathLaws.Poisson.q (n - m) (y - x) ^ 2 :=
by
  exact poisson_sq_product_zero_order_impl n m hmn y x hxy nv yv

end KPZHorizon

end
