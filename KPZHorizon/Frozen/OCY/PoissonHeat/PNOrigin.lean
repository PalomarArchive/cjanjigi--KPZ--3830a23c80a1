module

public import KPZHorizon.Frozen.OCY.PoissonHeat.PN

@[expose] public section

namespace KPZHorizon

noncomputable def pNOrigin (N : ℕ+) (t y : ℝ) : ℝ :=
  pN N t y 0 0

end KPZHorizon

end
