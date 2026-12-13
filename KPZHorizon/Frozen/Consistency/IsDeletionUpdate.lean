module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.Multiline.IsMultilineUpdate
public import KPZHorizon.Frozen.Consistency.DeletionTail
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def is_deletion_update (β : PositiveTemperature) {n : ℕ} (i : Fin (n + 1))
    (Y : Fin (n + 1) → PinnedPath) (Z : Fin n → PinnedPath) : Prop :=
  ∃ (C : Fin (n - i.1 + 1) → PinnedPath) (Yhat : Fin (n - i.1) → PinnedPath),
    is_multiline_update β (Y i) (deletionTail i Y) C Yhat ∧
      ∀ j : Fin n, Z j = if h : j.1 < i.1 then Y (i.succAbove j)
        else Yhat ⟨j.1 - i.1, by omega⟩

end KPZHorizon

end
