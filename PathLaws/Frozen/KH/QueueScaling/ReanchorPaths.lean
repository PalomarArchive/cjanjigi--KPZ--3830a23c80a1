module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.QueueScaling.ReanchorPinned
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

namespace PathLaws.Queues

noncomputable def reanchorPaths (a : ℝ) {n : ℕ}
    (Y : Fin n → PinnedPath) : Fin n → PinnedPath :=
  fun i => reanchorPinned a (Y i)

end PathLaws.Queues

end
