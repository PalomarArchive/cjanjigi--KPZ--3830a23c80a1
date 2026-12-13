module

public import KPZHorizon.Frozen.OCY.GridIntegral.GridLevelGap
public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredSimplex

@[expose] public section

namespace KPZHorizon

def gridSimplex (k : ℕ) (N : ℕ+) (s t : ℝ) : Set (Fin k → ℝ) :=
  PathLaws.FlooredSimplex.flooredSimplex k N (gridLevelGap N s t)

end KPZHorizon

end
