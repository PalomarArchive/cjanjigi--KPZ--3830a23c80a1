module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.HasLeftSlope
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def ySpace (n : ℕ) (A : Set ℝ) : Set (Fin n → PinnedPath) :=
  {Y | ∃ a : Fin n → ℝ, (∀ i, a i ∈ A ∧ has_left_slope (Y i) (a i)) ∧ StrictMono a}

end KPZHorizon

end
