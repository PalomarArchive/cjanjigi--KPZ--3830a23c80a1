module

public import HermiteSobolev.Hermite.Ladder
public import HermiteSobolev.Hermite.SchwartzL2
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Orthonormality of the Hermite functions

Schwartz integration by parts makes creation and annihilation adjoint.
The Gaussian integral fixes the ground-state norm; the ladder identities
propagate it. Symmetry of the oscillator separates its distinct eigenvalues.
This proves the one-dimensional orthonormality input cited in `sec:WNsetting`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HermiteSobolev

private abbrev coord (f : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  SchwartzMap.smulLeftCLM ℝ (fun x : ℝ => x) f

private abbrev diff (f : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  SchwartzMap.derivCLM ℝ ℝ f

private abbrev pair (f g : SchwartzMap ℝ ℝ) : ℝ :=
  inner ℝ (f.toLp 2 (volume : Measure ℝ)) (g.toLp 2 (volume : Measure ℝ))

private theorem pair_integral (f g : SchwartzMap ℝ ℝ) :
    Integrable (fun x => f x * g x) ∧ pair f g = ∫ x, f x * g x :=
  schwartz_inner_toLp_eq_integral f g

private theorem pair_sub_left (f g k : SchwartzMap ℝ ℝ) :
    pair (f - g) k = pair f k - pair g k := by
  change inner ℝ (SchwartzMap.toLpCLM ℝ ℝ 2 volume (f - g)) _ = _
  rw [map_sub, inner_sub_left]
  rfl

private theorem pair_sub_right (f g k : SchwartzMap ℝ ℝ) :
    pair f (g - k) = pair f g - pair f k := by
  change inner ℝ _ (SchwartzMap.toLpCLM ℝ ℝ 2 volume (g - k)) = _
  rw [map_sub, inner_sub_right]
  rfl

private theorem pair_add_right (f g k : SchwartzMap ℝ ℝ) :
    pair f (g + k) = pair f g + pair f k := by
  change inner ℝ _ (SchwartzMap.toLpCLM ℝ ℝ 2 volume (g + k)) = _
  rw [map_add, inner_add_right]
  rfl

private theorem pair_smul_left (c : ℝ) (f g : SchwartzMap ℝ ℝ) :
    pair (c • f) g = c * pair f g := by
  change inner ℝ (SchwartzMap.toLpCLM ℝ ℝ 2 volume (c • f)) _ = _
  rw [map_smul, real_inner_smul_left]
  rfl

private theorem pair_smul_right (c : ℝ) (f g : SchwartzMap ℝ ℝ) :
    pair f (c • g) = c * pair f g := by
  change inner ℝ _ (SchwartzMap.toLpCLM ℝ ℝ 2 volume (c • g)) = _
  rw [map_smul, real_inner_smul_right]
  rfl

private theorem pair_coord (f g : SchwartzMap ℝ ℝ) :
    pair (coord f) g = pair f (coord g) := by
  rw [(pair_integral _ _).2, (pair_integral _ _).2]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [coord, SchwartzMap.smulLeftCLM_apply_apply (g := fun x : ℝ => x)
    (by fun_prop), smul_eq_mul]
  ring

private theorem pair_diff (f g : SchwartzMap ℝ ℝ) :
    pair f (diff g) = -pair (diff f) g := by
  rw [(pair_integral _ _).2, (pair_integral _ _).2]
  simpa only [diff, SchwartzMap.derivCLM_apply] using
    SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul f g

private theorem pair_creation (f g : SchwartzMap ℝ ℝ) :
    pair (coord f - diff f) g = pair f (coord g + diff g) := by
  rw [pair_sub_left, pair_add_right, pair_coord, pair_diff]
  ring

private theorem pair_oscillator (f g : SchwartzMap ℝ ℝ) :
    pair (coord (coord f) - diff (diff f)) g =
      pair f (coord (coord g) - diff (diff g)) := by
  rw [pair_sub_left, pair_sub_right, pair_coord, pair_coord]
  have hd : pair (diff (diff f)) g = pair f (diff (diff g)) := by
    rw [pair_diff, pair_diff, neg_neg]
  rw [hd]

/-- Hermite Schwartz representatives are orthonormal (the input cited in `sec:WNsetting`). -/
theorem Hermite.orthonormal
    (e : ℕ → SchwartzMap ℝ ℝ) (he : ∀ (n : ℕ) (x : ℝ), e n x = hermite n x) :
    Orthonormal ℝ (fun n => (e n).toLp 2 (volume : Measure ℝ)) := by
  have heq (n : ℕ) : (⇑(e n) : ℝ → ℝ) = hermite n := funext (he n)
  obtain ⟨_, hraise, hlower, heigen⟩ := Hermite.ladder
  -- Transfer the pointwise ladder identities to Schwartz representatives.
  have hr (n : ℕ) : coord (e n) - diff (e n) =
      Real.sqrt (2 * ((n : ℝ) + 1)) • e (n + 1) := by
    ext x
    simpa only [sub_apply, coord,
      SchwartzMap.smulLeftCLM_apply_apply (g := fun x : ℝ => x) (by fun_prop),
      diff, SchwartzMap.derivCLM_apply, smul_apply, smul_eq_mul,
      heq] using hraise n x
  have hl (n : ℕ) : coord (e (n + 1)) + diff (e (n + 1)) =
      Real.sqrt (2 * ((n : ℝ) + 1)) • e n := by
    ext x
    simpa only [add_apply, coord,
      SchwartzMap.smulLeftCLM_apply_apply (g := fun x : ℝ => x) (by fun_prop),
      diff, SchwartzMap.derivCLM_apply, smul_apply, smul_eq_mul,
      heq] using hlower n x
  have hev (n : ℕ) : coord (coord (e n)) - diff (diff (e n)) =
      (2 * (n : ℝ) + 1) • e n := by
    ext x
    simp only [sub_apply, coord,
      SchwartzMap.smulLeftCLM_apply_apply (g := fun x : ℝ => x) (by fun_prop),
      diff, SchwartzMap.derivCLM_apply, smul_apply, smul_eq_mul, heq]
    have hd : (⇑(diff (e n)) : ℝ → ℝ) = deriv (hermite n) := by
      ext y
      simp only [diff, SchwartzMap.derivCLM_apply, heq]
    rw [hd]
    nlinarith only [heigen n x]
  -- The Gaussian integral gives the normalized ground-state pairing.
  have hzero : pair (e 0) (e 0) = 1 := by
    rw [(pair_integral _ _).2]
    have hg (x : ℝ) : e 0 x =
        (Real.pi ^ (1 / 4 : ℝ))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
      simpa only [hermite, groundHermite, Nat.cast_zero, zero_div, Real.rpow_eq_pow,
        Real.rpow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, one_mul,
        inv_one, Function.iterate_zero, id_eq] using he 0 x
    have hexp (x : ℝ) : e 0 x * e 0 x =
        ((Real.pi ^ (1 / 4 : ℝ))⁻¹)^2 * Real.exp (-1 * x ^ 2) := by
      rw [hg]
      calc
        _ = ((Real.pi ^ (1 / 4 : ℝ))⁻¹)^2 *
            (Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2)) := by ring
        _ = _ := by
          rw [← Real.exp_add]
          congr 2
          ring
    simp_rw [hexp]
    rw [integral_const_mul, integral_gaussian, div_one]
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  -- Adjointness and the two ladder coefficients propagate the unit norm.
  have hnorm (n : ℕ) : pair (e n) (e n) = 1 := by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      have ha := pair_creation (e n) (e (n + 1))
      rw [hr, hl, pair_smul_left, pair_smul_right, ih] at ha
      exact (mul_left_cancel₀ (by positivity :
        Real.sqrt (2 * ((n : ℝ) + 1)) ≠ 0) ha)
  -- Symmetry of the oscillator makes distinct eigenvectors orthogonal.
  have horth (m n : ℕ) (hmn : m ≠ n) : pair (e m) (e n) = 0 := by
    have ha := pair_oscillator (e m) (e n)
    rw [hev, hev, pair_smul_left, pair_smul_right] at ha
    have hne : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast hmn
    have hc : (2 * (m : ℝ) + 1) - (2 * (n : ℝ) + 1) ≠ 0 := by
      intro hc
      apply hne
      linarith only [hc]
    exact (mul_eq_zero.mp (by nlinarith only [ha] :
      ((2 * (m : ℝ) + 1) - (2 * (n : ℝ) + 1)) * pair (e m) (e n) = 0)).resolve_left hc
  rw [orthonormal_iff_ite]
  intro m n
  split_ifs with hmn
  · subst n
    exact hnorm m
  · exact horth m n hmn


/-- Schwartz representatives of the Hermite functions are orthonormal in L²
(the input cited in `sec:WNsetting`). -/
theorem hermite_orthonormal
    (e : ℕ → SchwartzMap ℝ ℝ) (he : ∀ (n : ℕ) (x : ℝ), e n x = hermite n x) :
    Orthonormal ℝ (fun n => (e n).toLp 2 (volume : Measure ℝ)) :=
  Hermite.orthonormal e he

end HermiteSobolev
