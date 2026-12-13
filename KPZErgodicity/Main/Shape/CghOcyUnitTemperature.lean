module

public import KPZHorizon.OCY.ScalingPrefactor

import PathLaws.Polymer.SemiDiscrete.KernelAux
import Mathlib.Tactic
@[expose] public section

open PathLaws.Polymer.SemiDiscrete KPZHorizon

namespace KPZErgodicity

/-- The open finite-curve domain in H `ZNshort` and CH `d.cntx`. -/
noncomputable def ocyTopDomain (N : ℕ+) (d : Set.Ioi (0 : ℝ)) : Set ℝ :=
  {x | 0 < ocyBrownianCoordinate N d ((d : ℝ) ^ (2 / 3 : ℝ) * x)}

/-- The jump count in H `ZNshort`, after the shift of level convention. -/
noncomputable def ocyJumpCount (N : ℕ+) (d : Set.Ioi (0 : ℝ)) : ℕ :=
  ⌊(d : ℝ) * (N : ℝ)⌋.toNat

/-- The dilated and shifted rows in H `ZNshort` and CH `d.cntx`. -/
noncomputable def unitTemperatureRows (B : Environment) (γ : InverseTemperature) :
    Environment :=
  fun r => ⟨fun v => γ.1 * B (r - 1) (v / γ.1 ^ 2), by fun_prop⟩

private theorem simplexWeight_unit_temperature (B : Environment) (γ : InverseTemperature) (m : ℤ) (n : ℕ)
    (x y : ℝ) (w : Fin n → ℝ) :
    simplexWeight (unitTemperatureRows B γ) (⟨(1 : ℝ), by norm_num⟩ : InverseTemperature) (m + 1) n
      (γ.1 ^ 2 * x) (γ.1 ^ 2 * y) (fun i => γ.1 ^ 2 * w i) =
    simplexWeight B γ m n x y w := by
  -- Dilation commutes with adjoining the two endpoint coordinates.
  have hs : (Fin.snoc (fun i => γ.1 ^ 2 * w i) (γ.1 ^ 2 * y) : Fin (n+1) → ℝ) =
      fun i => γ.1 ^ 2 * (Fin.snoc w y : Fin (n+1) → ℝ) i := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hc : (Fin.cons (γ.1 ^ 2 * x) (fun i => γ.1 ^ 2 * w i) : Fin (n+1) → ℝ) =
      fun i => γ.1 ^ 2 * (Fin.cons x w : Fin (n+1) → ℝ) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  -- The level shift cancels and each dilated time is divided by gamma squared.
  unfold simplexWeight
  rw [hs, hc]
  simp only [one_mul, unitTemperatureRows, ContinuousMap.coe_mk]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi_eq : m + 1 + (i.val : ℤ) - 1 = m + (i.val : ℤ) := by omega
  rw [hi_eq, ← mul_sub]
  congr 2 <;> congr 1 <;> field_simp [ne_of_gt (show 0 < γ.1 from γ.2)]

private theorem simplexIntegral_unit_temperature (B : Environment) (γ : InverseTemperature) (m : ℤ) (n : ℕ)
    (x y : ℝ) (hxy : x < y) :
    (∫ w in simplex n (γ.1^2*x) (γ.1^2*y),
      simplexWeight (unitTemperatureRows B γ) (⟨(1:ℝ), by norm_num⟩ : InverseTemperature)
        (m+1) n (γ.1^2*x) (γ.1^2*y) w) =
    (γ.1^2)^n * ∫ w in simplex n x y, simplexWeight B γ m n x y w := by
  -- Positive dilation carries both ordered endpoints to ordered endpoints.
  have hg : 0 < γ.1 ^ 2 := sq_pos_of_pos (show 0 < γ.1 from γ.2)
  have hscaled : γ.1 ^ 2 * x < γ.1 ^ 2 * y := mul_lt_mul_of_pos_left hxy hg
  -- Compare both integrals on the unit simplex, including dimension zero.
  have h₁ := (integral_simplex_affine n x y hxy (simplexWeight B γ m n x y)
    (continuous_simplexWeight B γ m n x y)).2.2
  have h₂ := (integral_simplex_affine n (γ.1^2*x) (γ.1^2*y) hscaled
    (simplexWeight (unitTemperatureRows B γ) (⟨(1:ℝ), by norm_num⟩ : InverseTemperature)
      (m+1) n (γ.1^2*x) (γ.1^2*y))
    (continuous_simplexWeight _ _ _ _ _ _)).2.2
  rw [h₁, h₂]
  -- Match the two integrands coordinate by coordinate.
  have hw : (fun w : Fin n → ℝ => simplexWeight (unitTemperatureRows B γ)
      (⟨(1:ℝ), by norm_num⟩ : InverseTemperature) (m+1) n (γ.1^2*x) (γ.1^2*y)
        (fun i => γ.1^2*x + (γ.1^2*y - γ.1^2*x) * w i)) =
      (fun w => simplexWeight B γ m n x y (fun i => x + (y-x)*w i)) := by
    funext w
    have he : (fun i => γ.1^2*x + (γ.1^2*y - γ.1^2*x) * w i) =
        (fun i => γ.1^2 * (x + (y-x)*w i)) := by
      funext i
      ring
    rw [he]
    exact simplexWeight_unit_temperature B γ m n x y _
  -- The ratio of the affine Jacobians is the required power.
  rw [hw]
  rw [← mul_sub, mul_pow, mul_assoc]

/-- H `ZNshort` and CH `d.cntx`: Brownian dilation and the level shift give
unit-temperature rows with the exact jump-simplex Jacobian. -/
theorem scaled_ocy_kernel_unit_temperature_reparametrization
    (B : Environment) (γ : InverseTemperature) (N : ℕ+) (d : Set.Ioi (0 : ℝ))
    (x : ocyTopDomain N d) :
    (⌊(d : ℝ) * (N : ℝ)⌋ : ℤ) = (ocyJumpCount N d : ℤ) ∧
    scaledOcyKernel B γ N
        ⟨(0, 0, (d : ℝ), (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩ =
      ocyScalingPrefactor N γ 0 d 0 ((d : ℝ) ^ (2 / 3 : ℝ) * x.1) *
        (zSd (unitTemperatureRows B γ) ⟨1, zero_lt_one⟩
          ⟨(1, (ocyJumpCount N d : ℤ) + 1), by omega⟩
          ⟨(0, γ.1 ^ 2 * ocyBrownianCoordinate N d
            ((d : ℝ) ^ (2 / 3 : ℝ) * x.1)),
            (mul_pos (sq_pos_of_pos γ.2) x.2).le⟩).1 /
        (γ.1 ^ 2) ^ ocyJumpCount N d := by
  -- The nonnegative floor is exactly the natural jump count.
  have hfloor : 0 ≤ ⌊(d : ℝ) * (N : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg (le_of_lt d.2) (Nat.cast_nonneg N.val))
  have hcount : (⌊(d : ℝ) * (N : ℝ)⌋ : ℤ) = (ocyJumpCount N d : ℤ) := by
    simp [ocyJumpCount, Int.toNat_of_nonneg hfloor]
  refine ⟨hcount, ?_⟩
  -- The domain supplies positive duration for the prefactor identity.
  have hzero : ocyBrownianCoordinate N 0 0 = 0 := by simp [ocyBrownianCoordinate]
  have hpos : 0 < ocyBrownianCoordinate N d ((d : ℝ) ^ (2 / 3 : ℝ) * x.1) := x.2
  have hker := scaled_ocy_kernel_eq_prefactor_identity B γ N
    ⟨(0, 0, (d : ℝ), (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩ (by simpa [hzero] using hpos.le)
  rw [hker]
  -- Transfer the partition integral by dilation and the shift of levels.
  have htrans := simplexIntegral_unit_temperature B γ 0 (ocyJumpCount N d) 0
    (ocyBrownianCoordinate N d ((d : ℝ) ^ (2 / 3 : ℝ) * x.1)) hpos
  have hpow : (γ.1 ^ 2) ^ ocyJumpCount N d ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (sq_pos_of_pos γ.2))
  -- Unfold both integrals at their common dimension and cancel the Jacobian.
  have hdim₁ : (⌊(d : ℝ) * (N : ℝ)⌋ - ⌊(0 : ℝ) * (N : ℝ)⌋).toNat = ocyJumpCount N d := by
    simp [ocyJumpCount]
  have hdim₂ : (((ocyJumpCount N d : ℤ) + 1) - 1).toNat = ocyJumpCount N d := by simp
  dsimp only [zSd]
  rw [hdim₁, hdim₂, hzero]
  simp only [mul_zero, zero_add] at htrans
  rw [show ⌊(0 : ℝ) * (N : ℝ)⌋ = (0 : ℤ) by simp]
  rw [htrans]
  field_simp [hpow]

end KPZErgodicity

end
