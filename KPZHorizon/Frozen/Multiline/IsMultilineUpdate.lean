module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def is_multiline_update (β : PositiveTemperature) {n : ℕ}
    (B : PinnedPath) (Y : Fin n → PinnedPath)
    (C : Fin (n + 1) → PinnedPath) (Ybar : Fin n → PinnedPath) : Prop :=
  C 0 = B ∧ ∀ i : Fin n,
    is_r β (C i.castSucc) (Y i) (C i.succ) ∧
      is_d β (C i.castSucc) (Y i) (Ybar i)

end KPZHorizon

end
