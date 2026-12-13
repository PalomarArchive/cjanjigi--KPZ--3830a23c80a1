module

public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace KPZInvariance

abbrev PositiveProfile := {u : C(ℝ, ℝ) // ∀ x : ℝ, 0 < u x}

end KPZInvariance
