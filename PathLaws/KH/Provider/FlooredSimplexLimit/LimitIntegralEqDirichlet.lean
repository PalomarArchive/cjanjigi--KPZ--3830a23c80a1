module

public import PathLaws.Integration.FlooredSimplexInterior

@[expose] public section

open MeasureTheory Filter

namespace PathLaws.FlooredSimplex

/-- H `limit_int`: cumulative sums identify the limiting density with the Dirichlet weight. -/
theorem limit_integral_eq_dirichlet_provider (k : ℕ) (L : ℝ) (hL : 0 < L) :
    Integrable (limitDensity k L) volume ∧
      Integrable (PathLaws.Simplex.dirichletWeight k 0 L (fun _ => (1 : ℝ) / 2))
        (PathLaws.Simplex.simplexMeasure k 0 L) ∧
      (∫ v, limitDensity k L v) =
        ∫ v, PathLaws.Simplex.dirichletWeight k 0 L (fun _ => (1 : ℝ) / 2) v
          ∂PathLaws.Simplex.simplexMeasure k 0 L :=
by
  exact limit_integral_eq_dirichlet_impl k L hL

end PathLaws.FlooredSimplex

end
