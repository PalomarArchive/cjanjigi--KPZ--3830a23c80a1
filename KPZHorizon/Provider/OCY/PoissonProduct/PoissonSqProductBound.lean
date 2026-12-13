module

public import KPZHorizon.OCY.PoissonProduct

@[expose] public section

namespace KPZHorizon

/-- H `lem:q2prod`, KH-E38: the Stirling comparison for squared masses. -/
theorem poisson_sq_product_bound_provider :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∀ n m : ℤ, m ≤ n → ∀ y x : ℝ, x < y →
        ∀ nv : levelSimplex k m n, ∀ yv : PathLaws.Simplex.orderedSimplex k x y,
          poissonSqProduct k m n x y nv yv ≤ C ^ k * poissonG k m n x y nv yv :=
by
  exact poisson_sq_product_bound_impl

end KPZHorizon

end
