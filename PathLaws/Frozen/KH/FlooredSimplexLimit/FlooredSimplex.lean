module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace PathLaws.FlooredSimplex

def flooredSimplex (k : ℕ) (N : ℕ+) (m : ℤ) : Set (Fin k → ℝ) :=
  {v | (∀ i, 0 < v i) ∧ ∑ i : Fin k, ⌊(N : ℝ) * v i⌋ ≤ m}

end PathLaws.FlooredSimplex

end
