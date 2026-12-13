module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

namespace PathLaws.Queues

noncomputable def addDriftPinned (α : ℝ) (f : PinnedPath) : PinnedPath :=
  ⟨⟨fun x => f x + α * x, f.1.continuous.add (continuous_const.mul continuous_id)⟩,
    by simp only [ContinuousMap.coe_mk, mul_zero, add_zero, f.2]⟩

end PathLaws.Queues

end
