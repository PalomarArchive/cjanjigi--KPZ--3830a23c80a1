module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.QueueScaling.TTransform
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

namespace PathLaws.Queues

noncomputable def tTransformPinned (γ : PositiveTemperature) (α : ℝ)
    (f : PinnedPath) : PinnedPath :=
  ⟨tTransform γ α f.1, by simp only [tTransform, ContinuousMap.coe_mk,
    mul_zero, f.2, add_zero]⟩

end PathLaws.Queues

end
