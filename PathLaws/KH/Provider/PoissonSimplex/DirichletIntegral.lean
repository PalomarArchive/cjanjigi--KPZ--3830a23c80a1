module

public import PathLaws.Integration.DirichletSimplex

@[expose] public section

open MeasureTheory

namespace PathLaws.Simplex

/-- H `eq:Dir_int`: the length-scaled Dirichlet integral, including integrability. -/
theorem dirichlet_integral_provider (k : ℕ) (x y : ℝ) (hxy : x < y)
    (a : Fin (k + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    Integrable (dirichletWeight k x y a) (simplexMeasure k x y) ∧
      (∫ v, dirichletWeight k x y a v ∂simplexMeasure k x y) =
        (y - x) ^ ((∑ i : Fin (k + 1), a i) - 1) *
          (∏ i : Fin (k + 1), Real.Gamma (a i)) /
            Real.Gamma (∑ i : Fin (k + 1), a i) := by
  exact dirichlet_integral_impl k x y hxy a ha

end PathLaws.Simplex

end
