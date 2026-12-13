module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace PathLaws.FlooredSimplex

def positiveSimplex (k : ℕ) (L : ℝ) : Set (Fin k → ℝ) :=
  {v | (∀ i, 0 < v i) ∧ ∑ i : Fin k, v i < L}

end PathLaws.FlooredSimplex

end
