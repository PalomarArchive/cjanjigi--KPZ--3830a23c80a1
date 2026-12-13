module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

open scoped NNReal

namespace KPZHorizon

abbrev NonnegativeHalfIntegralPath :=
  {Y : C(ℝ≥0, ℝ) // ∀ y : ℝ≥0, 0 ≤ Y y}

end KPZHorizon

end
