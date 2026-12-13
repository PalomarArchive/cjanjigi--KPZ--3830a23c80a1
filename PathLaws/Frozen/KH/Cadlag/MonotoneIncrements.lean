module

public import PathLaws.Frozen.KH.Cadlag.IncrementLe
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

def monotone_increments {ι : Type*} [Preorder ι] (f : ι → C(ℝ, ℝ)) : Prop :=
  ∀ i j, i ≤ j → increment_le (f i) (f j)

end PathLaws.Cadlag

end
