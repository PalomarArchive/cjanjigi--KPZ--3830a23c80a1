module

public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace KPZHorizon

def subvectorDrifts {n k : ℕ} (lam : OrderedDrifts n)
    (ι : Fin k ↪o Fin n) : OrderedDrifts k :=
  ⟨lam.1 ∘ ι, lam.2.comp ι.strictMono⟩

end KPZHorizon

end
