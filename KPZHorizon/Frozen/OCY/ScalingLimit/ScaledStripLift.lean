module
public import KPZHorizon.Frozen.OCY.StripCoupling.StripLift
public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyNoiseShearInv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace KPZHorizon

noncomputable def scaledStripLift (N : ℕ+) (f : ℤ × ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ :=
  (N : ℝ) ^ (3 / 4 : ℝ) * stripLift f (ocyNoiseShearInv N z)

end KPZHorizon

end
