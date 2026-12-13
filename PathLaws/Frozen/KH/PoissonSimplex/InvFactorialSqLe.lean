-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import PathLaws.KH.Provider.PoissonSimplex.InvFactorialSqLe

@[expose] public section


namespace PathLaws.Poisson

theorem inv_factorial_sq_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j : ℕ,
      1 / (j.factorial : ℝ) ^ 2 ≤
        C₀ * (2 : ℝ) ^ (2 * j) /
          ((2 * j).factorial * Real.sqrt (Real.pi * (max j 1 : ℕ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Poisson.inv_factorial_sq_le_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Poisson

end
-- FROZEN_ANCHOR_SUFFIX_END
