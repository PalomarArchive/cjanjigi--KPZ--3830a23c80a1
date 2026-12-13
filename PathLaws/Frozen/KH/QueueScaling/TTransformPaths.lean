module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.QueueScaling.TTransformPinned
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

namespace PathLaws.Queues

noncomputable def tTransformPaths (γ : PositiveTemperature) (α : ℝ) {n : ℕ}
    (Y : Fin n → PinnedPath) : Fin n → PinnedPath :=
  fun i => tTransformPinned γ α (Y i)

end PathLaws.Queues

end
