module

public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.BI.P2TwoSided.ReanchorPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

namespace PathLaws.Queues

noncomputable def reanchorPinned (a : ℝ) (f : PinnedPath) : PinnedPath :=
  ⟨PathLaws.reanchorPath a f.1, by
    simp only [PathLaws.reanchorPath, ContinuousMap.coe_mk, zero_add, sub_self]⟩

end PathLaws.Queues

end
