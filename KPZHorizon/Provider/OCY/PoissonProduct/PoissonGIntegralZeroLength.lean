module

public import KPZHorizon.OCY.PoissonProduct

@[expose] public section

open MeasureTheory

namespace KPZHorizon

/-- H `lem:q2prod` and `eq:Dir_int`: the degenerate simplex case. -/
theorem poisson_g_integral_zero_length_provider (k : ℕ) (n m : ℤ) (hmn : m ≤ n)
    (x : ℝ) (nv : levelSimplex k m n) :
    Integrable (poissonG k m n x x nv) (PathLaws.Simplex.simplexMeasure k x x) ∧
      (∫ yv, poissonG k m n x x nv yv ∂PathLaws.Simplex.simplexMeasure k x x) = 0 :=
by
  exact poisson_g_integral_zero_length_impl k n m hmn x nv

end KPZHorizon

end
