module

public import KPZHorizon.Frozen.Horizon.HorizonPath

@[expose] public section

namespace KPZHorizon

def horizonDriftProcess (y : ℝ) : ℝ → HorizonPath → ℝ :=
  fun lam F => F.1 lam y

end KPZHorizon

end
