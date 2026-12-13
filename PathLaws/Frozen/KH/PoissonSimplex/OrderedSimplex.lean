module

public import Mathlib.Basic.Real.Basic
public import PathLaws.Frozen.KH.PoissonSimplex.WithEndpoints

@[expose] public section


namespace PathLaws.Simplex

def orderedSimplex (k : ℕ) (x y : ℝ) : Set (Fin k → ℝ) :=
  {v | StrictMono (withEndpoints k x y v)}

end PathLaws.Simplex

end
