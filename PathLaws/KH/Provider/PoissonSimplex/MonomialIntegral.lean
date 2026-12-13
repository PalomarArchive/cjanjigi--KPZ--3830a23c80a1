module

public import PathLaws.Integration.DirichletSimplex
public import PathLaws.Frozen.KH.PoissonSimplex.MonomialWeight

@[expose] public section

open MeasureTheory

namespace PathLaws.Simplex

/-- H `eq:Dir_int`: integer exponents specialize the Dirichlet mass to factorials. -/
theorem monomial_integral_provider (k : ℕ) (x y : ℝ) (hxy : x < y)
    (p : Fin (k + 1) → ℕ) :
    Integrable (monomialWeight k x y p) (simplexMeasure k x y) ∧
      (∫ v, monomialWeight k x y p v ∂simplexMeasure k x y) =
        (y - x) ^ ((∑ i : Fin (k + 1), p i) + k) *
          (∏ i : Fin (k + 1), (p i).factorial : ℕ) /
            (((∑ i : Fin (k + 1), p i) + k).factorial : ℝ) := by
  exact monomial_integral_impl k x y hxy p

end PathLaws.Simplex

end
