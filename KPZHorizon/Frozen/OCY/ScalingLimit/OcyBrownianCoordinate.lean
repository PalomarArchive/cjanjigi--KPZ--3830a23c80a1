module
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace KPZHorizon

noncomputable def ocyBrownianCoordinate (N : ℕ+) (t y : ℝ) : ℝ :=
  t * (N : ℝ) + y * Real.sqrt (N : ℝ)

end KPZHorizon

end
