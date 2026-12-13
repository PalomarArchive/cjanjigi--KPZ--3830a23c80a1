module

public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.Consistency.SubvectorDrifts
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace KPZHorizon

def deleteDrifts {n : ℕ} (lam : OrderedDrifts (n + 1))
    (i : Fin (n + 1)) : OrderedDrifts n := subvectorDrifts lam i.succAboveOrderEmb

end KPZHorizon

end
