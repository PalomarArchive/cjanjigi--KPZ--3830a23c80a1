module

public import KPZHorizon.OCY.PoissonProduct

@[expose] public section

open MeasureTheory

namespace KPZHorizon

/-- H `eq:Dir_int`: the comparison kernel mass from Dirichlet integration. -/
theorem poisson_g_integral_provider (k : ℕ) (hk : 0 < k) (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex k m n) :
    Integrable (poissonG k m n x y nv) (PathLaws.Simplex.simplexMeasure k x y) ∧
      (∫ yv, poissonG k m n x y nv yv ∂PathLaws.Simplex.simplexMeasure k x y) =
        (2 : ℝ) ^ (2 * (n - m).toNat) * ((n - m).toNat.factorial : ℝ) ^ 2 *
            (y - x) ^ k * PathLaws.Poisson.q (n - m) (y - x) ^ 2 /
          (Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
            ((2 * (n - m).toNat + k).factorial : ℝ)) *
          ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k m n nv i) 1 : ℕ) :=
by
  exact poisson_g_integral_impl k hk n m hmn y x hxy nv

end KPZHorizon

end
