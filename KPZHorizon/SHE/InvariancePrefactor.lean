module

public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyScalingPrefactor
public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyBrownianCoordinate
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarTemperature
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarCenter

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

/-- H, equation `872` (prefactor): the invariant temperature gives the displayed
SHE scaling prefactor at initial time zero. -/
theorem she_invar_scaling_prefactor_impl (β : PositiveTemperature) (N : ℕ+)
    (t x y : ℝ) :
    ocyScalingPrefactor N (sheInvarTemperature β N) 0 t x y =
      Real.sqrt (N : ℝ) * Real.exp
        (-((N : ℝ) + β.1 ^ 2 * Real.sqrt (N : ℝ) / 2) * t -
          sheInvarCenter β N * (y - x)) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr N.pos
  -- Squaring the temperature changes the power of N to minus one half.
  have htemperature : (sheInvarTemperature β N).1 ^ 2 =
      β.1 ^ 2 * (N : ℝ) ^ (-1 / 2 : ℝ) := by
    dsimp [sheInvarTemperature]
    rw [mul_pow, ← Real.rpow_mul_natCast hN.le]
    norm_num
    ring
  -- The two factors of N in the exponent give the stated coefficients.
  have hsqrt : (sheInvarTemperature β N).1 ^ 2 * Real.sqrt (N : ℝ) = β.1 ^ 2 := by
    rw [htemperature, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hN]
    norm_num
  have hlinear : (sheInvarTemperature β N).1 ^ 2 * (N : ℝ) =
      β.1 ^ 2 * Real.sqrt (N : ℝ) := by
    rw [htemperature, Real.sqrt_eq_rpow, mul_assoc,
      ← Real.rpow_add_one hN.ne']
    norm_num
  -- Specialize s = 0 and compare the complete exponential arguments.
  unfold ocyScalingPrefactor sheInvarCenter
  rw [sub_zero]
  congr 2
  have htime : (N : ℝ) * (1 + (sheInvarTemperature β N).1 ^ 2 / 2) =
      (N : ℝ) + β.1 ^ 2 * Real.sqrt (N : ℝ) / 2 := by
    calc
      _ = (N : ℝ) + ((sheInvarTemperature β N).1 ^ 2 * (N : ℝ)) / 2 := by ring
      _ = _ := by rw [hlinear]
  have hspace : Real.sqrt (N : ℝ) * (1 + (sheInvarTemperature β N).1 ^ 2 / 2) =
      Real.sqrt (N : ℝ) + β.1 ^ 2 / 2 := by
    calc
      _ = Real.sqrt (N : ℝ) +
          ((sheInvarTemperature β N).1 ^ 2 * Real.sqrt (N : ℝ)) / 2 := by ring
      _ = _ := by rw [hsqrt]
  rw [neg_mul, htime, hspace]

end KPZHorizon
