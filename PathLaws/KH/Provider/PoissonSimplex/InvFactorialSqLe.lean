module

public import PathLaws.Poisson.SquaredProduct

@[expose] public section

namespace PathLaws.Poisson

/-- H `lem:q2prod`, KH-E38: the Stirling comparison for squared masses. -/
theorem inv_factorial_sq_le_provider :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j : ℕ,
      1 / (j.factorial : ℝ) ^ 2 ≤
        C₀ * (2 : ℝ) ^ (2 * j) /
          ((2 * j).factorial * Real.sqrt (Real.pi * (max j 1 : ℕ))) :=
by
  exact inv_factorial_sq_le_impl

end PathLaws.Poisson

end
