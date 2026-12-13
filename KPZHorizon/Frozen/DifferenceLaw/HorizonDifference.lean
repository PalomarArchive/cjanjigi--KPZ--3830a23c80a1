module

public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts

@[expose] public section

namespace KPZHorizon

def horizonDifference (lam : OrderedDrifts 2) (F : HorizonPath) : C(ℝ, ℝ) :=
  F.1 (lam.1 1) - F.1 (lam.1 0)

end KPZHorizon

end
