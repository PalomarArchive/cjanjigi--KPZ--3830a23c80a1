module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

def pinned_profiles {ι : Type*} (f : ι → C(ℝ, ℝ)) : Prop :=
  ∀ i, f i 0 = 0

end PathLaws.Cadlag

end
