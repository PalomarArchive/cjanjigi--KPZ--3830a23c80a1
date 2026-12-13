module

public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredSimplex

@[expose] public section

namespace PathLaws.FlooredSimplex

def boundaryCell (k : ℕ) (L : ℝ) (N : ℕ+) (m : ℤ)
    (A : Finset (Fin k)) (b : Bool) : Set (Fin k → ℝ) :=
  {v | v ∈ flooredSimplex k N m ∧
    (∀ i, v i ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) ↔ i ∈ A) ∧
    (L - ∑ i : Fin k, v i ≤ 2 / (N : ℝ) ↔ b = true)}

end PathLaws.FlooredSimplex

end
