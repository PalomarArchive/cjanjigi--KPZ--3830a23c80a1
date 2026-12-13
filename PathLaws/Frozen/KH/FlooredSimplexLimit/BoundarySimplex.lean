module

public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredSimplex
public import PathLaws.Frozen.KH.FlooredSimplexLimit.InteriorSimplex

@[expose] public section

namespace PathLaws.FlooredSimplex

def boundarySimplex (k : ℕ) (L : ℝ) (N : ℕ+) (m : ℤ) : Set (Fin k → ℝ) :=
  flooredSimplex k N m \ interiorSimplex k L N

end PathLaws.FlooredSimplex

end
