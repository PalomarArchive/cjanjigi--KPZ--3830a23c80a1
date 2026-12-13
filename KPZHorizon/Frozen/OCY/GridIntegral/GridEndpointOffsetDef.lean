module

public import KPZHorizon.Frozen.OCY.GridIntegral.GridLevelGap
public import PathLaws.Frozen.KH.FlooredSimplexLimit.EndpointOffset

@[expose] public section

namespace KPZHorizon

noncomputable def gridEndpointOffset (N : ℕ+) (s t : ℝ) : ℝ :=
  PathLaws.FlooredSimplex.endpointOffset (t - s) N (gridLevelGap N s t)

end KPZHorizon

end
