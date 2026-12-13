module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace KPZHorizon

abbrev PositiveTailIntegralPath :=
  {A : C(ℝ, ℝ) // ∀ y : ℝ, 0 < A y}

end KPZHorizon

end
