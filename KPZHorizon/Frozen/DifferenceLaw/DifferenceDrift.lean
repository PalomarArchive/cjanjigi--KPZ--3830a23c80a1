module

public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts

@[expose] public section

namespace KPZHorizon

noncomputable def differenceDrift (lam : OrderedDrifts 2) : ℝ :=
  lam.1 1 - lam.1 0

end KPZHorizon

end
