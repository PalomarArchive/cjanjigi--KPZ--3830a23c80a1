module

public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledOcyKernel
public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyScalingPrefactor
import Mathlib.Tactic.Ring

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `ZNshort` with KH-E45: the ordered scaled kernel has the stated normalization. -/
theorem scaled_ocy_kernel_eq_prefactor_identity (B : Environment) (γ : InverseTemperature)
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
  -- The endpoint premise selects the ordered branch in ZNshort.
  rw [scaledOcyKernel, dite_eq_left hxy]
  -- Substitute the real Brownian endpoints in the normalization of Y.
  have hexponent :
      -(ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
          ocyBrownianCoordinate N p.1.1 p.1.2.1) -
        γ.1 ^ 2 / 2 * (ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
          ocyBrownianCoordinate N p.1.1 p.1.2.1) =
      -(N : ℝ) * (1 + γ.1 ^ 2 / 2) * (p.1.2.2.1 - p.1.1) -
        Real.sqrt (N : ℝ) * (1 + γ.1 ^ 2 / 2) * (p.1.2.2.2 - p.1.2.1) := by
    unfold ocyBrownianCoordinate
    ring
  -- Factor the common exponential without changing the discrete level floors.
  unfold ySd ocyScalingPrefactor
  rw [hexponent]
  exact (mul_assoc _ _ _).symm

end KPZHorizon

end
