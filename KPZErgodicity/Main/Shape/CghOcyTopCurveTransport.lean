module

public import KPZErgodicity.Main.Shape.CghRescaledOcyTopCurve
public import PathLaws.Polymer.OCY.EnsemblePartition

import Mathlib.Tactic

@[expose] public section

open MeasureTheory PathLaws.Polymer.SemiDiscrete PathLaws.Polymer.OCY KPZHorizon

namespace KPZErgodicity

/-- H `ZNshort`, CGH `eq:Upsilon`, and O'Connell `dp`: the rescaled top
curve is the first OCY ensemble curve at the dilated clock, plus the explicit
affine correction. -/
theorem rescaled_ocy_top_curve_eq_ensemble
    (N : ℕ+) (d : Set.Ioi (0 : ℝ)) (B : Environment) (γ : InverseTemperature)
    (f : C(ocyTopDomain N d, ℝ)) (hf : is_rescaled_ocy_top_curve N d B γ f)
    (T : OCYTransform (ocyJumpCount N d))
    (hB : ∀ i : Fin (ocyJumpCount N d + 1),
      unitTemperatureRows B γ ((i.1 : ℤ) + 1) 0 = 0)
    (x : ocyTopDomain N d) :
    f x = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
      T.1 (reversedRows (ocyJumpCount N d)
        (fun r => unitTemperatureRows B γ (r + 1))) 0
        ⟨γ.1 ^ 2 * ocyBrownianCoordinate N d
          ((d : ℝ) ^ (2 / 3 : ℝ) * x.1), mul_pos (sq_pos_of_pos γ.2) x.2⟩ +
      (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (Real.log (Real.sqrt (N : ℝ)) -
          (N : ℝ) * (1 + γ.1 ^ 2 / 2) * (d : ℝ) -
          (ocyJumpCount N d : ℝ) * Real.log (γ.1 ^ 2) + (d : ℝ) / 24) +
      (-(d : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt (N : ℝ) *
        (1 + γ.1 ^ 2 / 2) * (d : ℝ) ^ (2 / 3 : ℝ)) * x.1 := by
  let m := ocyJumpCount N d
  let E : Environment := fun r => unitTemperatureRows B γ (r + 1)
  let t : PositiveTime := ⟨γ.1 ^ 2 * ocyBrownianCoordinate N d
    ((d : ℝ) ^ (2 / 3 : ℝ) * x.1), mul_pos (sq_pos_of_pos γ.2) x.2⟩
  -- Compare the integrands at every common vector of jump times.
  have hz : (zSd (unitTemperatureRows B γ) ⟨1, zero_lt_one⟩
      ⟨(1, (m : ℤ) + 1), by omega⟩ ⟨(0, t.1), t.2.le⟩).1 =
      (zSd E ⟨1, zero_lt_one⟩ ⟨(0, (m : ℤ)), by positivity⟩
        ⟨(0, t.1), t.2.le⟩).1 := by
    dsimp only [zSd]
    have h₁ : ((m : ℤ) + 1 - 1).toNat = m := by simp
    have h₂ : ((m : ℤ) - 0).toNat = m := by simp
    rw [h₁, h₂]
    congr 1
    funext w
    simp only [simplexWeight, E, add_comm, add_zero]
  -- The accepted OCY identity supplies strict positivity and the top coordinate.
  have hoc := ocy_first_curve_eq_log_zSd_provider m T E (by simpa [E, m] using hB) t
  have hk := (scaled_ocy_kernel_unit_temperature_reparametrization B γ N d x).2
  change _ = ocyScalingPrefactor N γ 0 d 0 _ *
    (zSd (unitTemperatureRows B γ) ⟨1, zero_lt_one⟩
      ⟨(1, (m : ℤ) + 1), by omega⟩ ⟨(0, t.1), t.2.le⟩).1 / (γ.1 ^ 2) ^ m at hk
  rw [hz] at hk
  -- Split the positive product and Jacobian, then expand the prefactor.
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast N.2)
  have hpref : 0 < ocyScalingPrefactor N γ 0 d 0
      ((d : ℝ) ^ (2 / 3 : ℝ) * x.1) := by
    unfold ocyScalingPrefactor
    positivity
  have hpow : 0 < (γ.1 ^ 2) ^ m := pow_pos (sq_pos_of_pos γ.2) _
  rw [(hf x).2, hk, Real.log_div (ne_of_gt (mul_pos hpref hoc.1)) (ne_of_gt hpow),
    Real.log_mul (ne_of_gt hpref) (ne_of_gt hoc.1), Real.log_pow, ← hoc.2]
  unfold ocyScalingPrefactor
  rw [Real.log_mul (ne_of_gt hsqrt) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  dsimp only [m, E, t]
  ring

end KPZErgodicity

end
