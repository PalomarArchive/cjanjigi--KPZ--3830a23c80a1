module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

def increment_le (f g : C(ℝ, ℝ)) : Prop :=
  ∀ x y : ℝ, x ≤ y → f y - f x ≤ g y - g x

end PathLaws.Cadlag

end
