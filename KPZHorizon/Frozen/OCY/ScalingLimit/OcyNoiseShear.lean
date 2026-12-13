module
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace KPZHorizon

noncomputable def ocyNoiseShear (N : ℕ+) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / (N : ℝ), (z.2 - z.1) / Real.sqrt (N : ℝ))

end KPZHorizon

end
