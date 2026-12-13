module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace PathLaws.FlooredSimplex

def interiorSimplex (k : ℕ) (L : ℝ) (N : ℕ+) : Set (Fin k → ℝ) :=
  {v | (∀ i, ((k + 1 : ℕ) : ℝ) / (N : ℝ) < v i) ∧
    2 / (N : ℝ) < L - ∑ i : Fin k, v i}

end PathLaws.FlooredSimplex

end
