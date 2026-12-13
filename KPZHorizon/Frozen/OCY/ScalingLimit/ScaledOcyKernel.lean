module
public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyBrownianCoordinate
public import KPZHorizon.Frozen.OCY.Mild.YSd
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

noncomputable def scaledOcyKernel (B : Environment) (γ : InverseTemperature)
    (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) : ℝ :=
  if h : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 then
    Real.sqrt (N : ℝ) * ySd B γ
      ⟨(⌊p.1.1 * (N : ℝ)⌋, ⌊p.1.2.2.1 * (N : ℝ)⌋),
        Int.floor_le_floor (mul_le_mul_of_nonneg_right p.2.le (Nat.cast_nonneg N.val))⟩
      ⟨(ocyBrownianCoordinate N p.1.1 p.1.2.1,
        ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2), h⟩
  else 0

end KPZHorizon

end
