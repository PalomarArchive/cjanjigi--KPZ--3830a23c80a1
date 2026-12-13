module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IncrementLt
public import KPZHorizon.Frozen.StateSpace.YSpace
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def xSpace (n : ℕ) (A : Set ℝ) : Set (Fin n → PinnedPath) :=
  {η | η ∈ ySpace n A ∧ ∀ i j : Fin n, i.1 + 1 = j.1 → increment_lt (η i) (η j)}

end KPZHorizon

end
