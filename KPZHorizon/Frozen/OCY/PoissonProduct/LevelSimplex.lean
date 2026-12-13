module

public import PathLaws.Frozen.KH.PoissonSimplex.WithEndpoints

@[expose] public section


namespace KPZHorizon

def levelSimplex (k : ℕ) (m n : ℤ) : Set (Fin k → ℤ) :=
  {v | Monotone (PathLaws.Simplex.withEndpoints k m n v)}

end KPZHorizon

end
