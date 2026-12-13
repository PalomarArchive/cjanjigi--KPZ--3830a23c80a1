module

public import KPZHorizon.OCY.ScalingPrefactor

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `ZNshort` with KH-E45: normalization of the ordered scaled OCY kernel. -/
theorem scaled_ocy_kernel_eq_prefactor_provider (B : Environment) (γ : InverseTemperature)
    (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2) :
    scaledOcyKernel B γ N p =
      ocyScalingPrefactor N γ p.1.1 p.1.2.2.1 p.1.2.1 p.1.2.2.2 *
        (zSd B γ
          ⟨(⌊p.1.1 * (N : ℝ)⌋, ⌊p.1.2.2.1 * (N : ℝ)⌋),
            Int.floor_le_floor (mul_le_mul_of_nonneg_right p.2.le (Nat.cast_nonneg N.val))⟩
          ⟨(ocyBrownianCoordinate N p.1.1 p.1.2.1,
            ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2), hxy⟩).1 :=
by
  exact scaled_ocy_kernel_eq_prefactor_identity B γ N p hxy

end KPZHorizon

end
