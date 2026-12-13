module

public import KPZHorizon.OCY.PoissonProduct

@[expose] public section

open MeasureTheory

namespace KPZHorizon

/-- H `eq:Dir_int`: the comparison kernel mass from Dirichlet integration. -/
theorem poisson_g_integral_zero_order_provider (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex 0 m n) :
    Integrable (poissonG 0 m n x y nv) (PathLaws.Simplex.simplexMeasure 0 x y) ∧
      (∫ yv, poissonG 0 m n x y nv yv ∂PathLaws.Simplex.simplexMeasure 0 x y) =
        Real.exp (-2 * (y - x)) * (2 : ℝ) ^ (2 * (n - m).toNat) *
            (y - x) ^ (2 * (n - m).toNat) /
          (Real.sqrt Real.pi * ((2 * (n - m).toNat).factorial : ℝ) *
            Real.sqrt (max (n - m).toNat 1 : ℕ)) :=
by
  exact poisson_g_integral_zero_order_impl n m hmn y x hxy nv

end KPZHorizon

end
