module
public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyBrownianCoordinate

@[expose] public section

namespace KPZHorizon

noncomputable def ocyNoiseShearInv (N : ℕ+) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (N : ℝ), ocyBrownianCoordinate N z.1 z.2)

end KPZHorizon

end
