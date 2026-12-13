-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledOcyKernel
public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyScalingPrefactor
import KPZHorizon.Provider.OCY.ScalingLimit.ScaledOcyKernelEqPrefactor

@[expose] public section

open MeasureTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem scaled_ocy_kernel_eq_prefactor (B : Environment) (γ : InverseTemperature)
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
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.scaled_ocy_kernel_eq_prefactor_provider B γ N p hxy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
