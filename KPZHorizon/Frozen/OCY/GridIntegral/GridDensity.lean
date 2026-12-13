module

public import KPZHorizon.Frozen.OCY.GridIntegral.GridLevelGap
public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredDensity

@[expose] public section

namespace KPZHorizon

noncomputable def gridDensity (k : ℕ) (N : ℕ+) (s t : ℝ) (v : Fin k → ℝ) : ℝ :=
  PathLaws.FlooredSimplex.flooredDensity k N (gridLevelGap N s t) v

end KPZHorizon

end
