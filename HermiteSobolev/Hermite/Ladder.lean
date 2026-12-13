module

public import HermiteSobolev.Frozen.Hermite.Hermite
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hermite ladder identities

The creation and annihilation commutator gives the ladder identities and the
one-dimensional oscillator eigenvalues used in `sec:WNsetting` and
`eq:HermiteEV`. Differentiation of the creation iterates is kept separate from
the factorial and square-root normalization.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HermiteSobolev

private def creation (f : ℝ → ℝ) (x : ℝ) : ℝ := x * f x - deriv f x

private def annihilation (f : ℝ → ℝ) (x : ℝ) : ℝ := x * f x + deriv f x

private def creationIterate (n : ℕ) : ℝ → ℝ := creation^[n] groundHermite

private def ladderNormalization (n : ℕ) : ℝ :=
  Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ)

private theorem creationIterate_succ (n : ℕ) :
    creationIterate (n + 1) = creation (creationIterate n) :=
  Function.iterate_succ_apply' creation n groundHermite

private theorem contDiff_creationIterate (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (creationIterate n) := by
  -- Multiplication by the coordinate and differentiation preserve smoothness.
  induction n with
  | zero => change ContDiff ℝ (⊤ : ℕ∞) groundHermite; unfold groundHermite; fun_prop
  | succ n ih =>
    rw [creationIterate_succ]
    exact (contDiff_id.mul ih).sub (contDiff_infty_iff_deriv.mp ih).2

private theorem annihilation_ground (x : ℝ) : annihilation groundHermite x = 0 := by
  -- The Gaussian is killed by the annihilation operator.
  unfold annihilation groundHermite
  rw [deriv_const_mul_field, deriv_exp (by fun_prop)]
  simp only [deriv_div_const, deriv.fun_neg, deriv_pow_field]
  ring

private theorem creation_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    creation (fun y => c * f y) x = c * creation f x := by
  dsimp only [creation]
  rw [deriv_const_mul_field]
  ring

private theorem annihilation_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    annihilation (fun y => c * f y) x = c * annihilation f x := by
  dsimp only [annihilation]
  rw [deriv_const_mul_field]
  ring

private theorem ladder_compositions (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    annihilation (creation f) x = creation (annihilation f) x + 2 * f x ∧
    creation (annihilation f) x + f x =
      -deriv (deriv f) x + x ^ 2 * f x := by
  -- The product rule gives AB = BA + 2 and BA + 1 = -∂² + x².
  have hd : Differentiable ℝ f := (contDiff_infty_iff_deriv.mp hf).1
  have hdd : Differentiable ℝ (deriv f) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).1
  have hm : DifferentiableAt ℝ (fun y => y * f y) x := by fun_prop
  unfold creation annihilation
  rw [deriv_fun_sub hm (hdd x), deriv_fun_add hm (hdd x),
    deriv_fun_mul differentiableAt_fun_id (hd x)]
  simp only [deriv_id'', one_mul]
  constructor <;> ring

private theorem annihilation_creationIterate_succ (n : ℕ) (x : ℝ) :
    annihilation (creationIterate (n + 1)) x =
      (2 * ((n : ℝ) + 1)) * creationIterate n x := by
  -- Commute A past one more B, starting from A applied to the Gaussian.
  induction n generalizing x with
  | zero =>
    rw [creationIterate_succ,
      (ladder_compositions _ (contDiff_creationIterate 0) x).1]
    have hg : annihilation (creationIterate 0) = fun _ => 0 :=
      funext annihilation_ground
    rw [hg]
    simp only [creation, mul_zero, deriv_const, sub_self, zero_add,
      Nat.cast_zero, mul_one]
  | succ n ih =>
    rw [creationIterate_succ,
      (ladder_compositions _ (contDiff_creationIterate (n + 1)) x).1]
    have hi : annihilation (creationIterate (n + 1)) =
        fun y => (2 * ((n : ℝ) + 1)) * creationIterate n y :=
      funext ih
    rw [hi, creation_const_mul, ← creationIterate_succ]
    push_cast
    ring

private theorem oscillator_creationIterate (n : ℕ) (x : ℝ) :
    -deriv (deriv (creationIterate n)) x + x ^ 2 * creationIterate n x =
      (2 * (n : ℝ) + 1) * creationIterate n x := by
  -- Combine the lowering identity with the two operator compositions.
  have hc := ladder_compositions _ (contDiff_creationIterate n) x
  have hl := annihilation_creationIterate_succ n x
  rw [creationIterate_succ] at hl
  calc
    _ = creation (annihilation (creationIterate n)) x + creationIterate n x :=
      hc.2.symm
    _ = annihilation (creation (creationIterate n)) x - creationIterate n x := by
      rw [hc.1]
      ring
    _ = _ := by rw [hl]; ring

private theorem ladderNormalization_succ (n : ℕ) :
    ladderNormalization (n + 1) =
      Real.sqrt (2 * ((n : ℝ) + 1)) * ladderNormalization n := by
  -- Separate the half-power of two and the factorial successor.
  have he : ((n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 / 2 := by
    push_cast
    ring
  dsimp only [ladderNormalization]
  simp only [Real.rpow_eq_pow]
  rw [he, Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem normalized_creation (n : ℕ) (x : ℝ) :
    creation (hermite n) x =
      Real.sqrt (2 * ((n : ℝ) + 1)) * hermite (n + 1) x := by
  -- The normalization ratio is the creation coefficient.
  have hs : Real.sqrt (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  change creation (fun y => (ladderNormalization n)⁻¹ * creationIterate n y) x = _
  rw [creation_const_mul, ← creationIterate_succ]
  change (ladderNormalization n)⁻¹ * creationIterate (n + 1) x =
    Real.sqrt (2 * ((n : ℝ) + 1)) *
      ((ladderNormalization (n + 1))⁻¹ * creationIterate (n + 1) x)
  rw [ladderNormalization_succ]
  field_simp

private theorem normalized_annihilation (n : ℕ) (x : ℝ) :
    annihilation (hermite (n + 1)) x =
      Real.sqrt (2 * ((n : ℝ) + 1)) * hermite n x := by
  -- The lowering factor uses the same normalization ratio and √a² = a.
  have hs : Real.sqrt (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))
  change annihilation
    (fun y => (ladderNormalization (n + 1))⁻¹ * creationIterate (n + 1) y) x = _
  rw [annihilation_const_mul, annihilation_creationIterate_succ]
  change (ladderNormalization (n + 1))⁻¹ *
    ((2 * ((n : ℝ) + 1)) * creationIterate n x) =
    Real.sqrt (2 * ((n : ℝ) + 1)) *
      ((ladderNormalization n)⁻¹ * creationIterate n x)
  rw [ladderNormalization_succ]
  field_simp
  rw [hsq]

/-- The Hermite functions are smooth at every order (the input cited in `sec:WNsetting`). -/
theorem contDiff_hermite (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (hermite n) := by
  -- Multiplication by the normalization preserves the smooth creation iterate.
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun x => (ladderNormalization n)⁻¹ * creationIterate n x)
  exact contDiff_const.mul (contDiff_creationIterate n)

/-- Hermite ladder identities and oscillator eigenvalues (`sec:WNsetting`, `eq:HermiteEV`). -/
theorem Hermite.ladder :
    (∀ x : ℝ, x * hermite 0 x + deriv (hermite 0) x = 0) ∧
    (∀ (n : ℕ) (x : ℝ),
      x * hermite n x - deriv (hermite n) x =
        Real.sqrt (2 * ((n : ℝ) + 1)) * hermite (n + 1) x) ∧
    (∀ (n : ℕ) (x : ℝ),
      x * hermite (n + 1) x + deriv (hermite (n + 1)) x =
        Real.sqrt (2 * ((n : ℝ) + 1)) * hermite n x) ∧
    (∀ (n : ℕ) (x : ℝ),
      -deriv (deriv (hermite n)) x + x ^ 2 * hermite n x =
        (2 * (n : ℝ) + 1) * hermite n x) := by
  refine ⟨?_, normalized_creation, normalized_annihilation, ?_⟩
  · intro x
    change annihilation (fun y => (ladderNormalization 0)⁻¹ * groundHermite y) x = 0
    rw [annihilation_const_mul, annihilation_ground, mul_zero]
  · intro n x
    -- Scalar multiplication commutes with both derivatives of the oscillator.
    change -deriv (deriv (fun y => (ladderNormalization n)⁻¹ * creationIterate n y)) x +
      x ^ 2 * ((ladderNormalization n)⁻¹ * creationIterate n x) =
      (2 * (n : ℝ) + 1) * ((ladderNormalization n)⁻¹ * creationIterate n x)
    rw [deriv_const_mul_field', deriv_const_mul_field]
    calc
      _ = (ladderNormalization n)⁻¹ *
          (-deriv (deriv (creationIterate n)) x + x ^ 2 * creationIterate n x) := by
        ring
      _ = _ := by rw [oscillator_creationIterate]; ring


/-- Creation and annihilation give the Hermite ladder and oscillator eigenvalues
(the input cited in `sec:WNsetting`, `eq:HermiteEV`). -/
theorem hermite_ladder :
    (∀ x : ℝ, x * hermite 0 x + deriv (hermite 0) x = 0) ∧
    (∀ (n : ℕ) (x : ℝ),
      x * hermite n x - deriv (hermite n) x =
        Real.sqrt (2 * ((n : ℝ) + 1)) * hermite (n + 1) x) ∧
    (∀ (n : ℕ) (x : ℝ),
      x * hermite (n + 1) x + deriv (hermite (n + 1)) x =
        Real.sqrt (2 * ((n : ℝ) + 1)) * hermite n x) ∧
    (∀ (n : ℕ) (x : ℝ),
      -deriv (deriv (hermite n)) x + x ^ 2 * hermite n x =
        (2 * (n : ℝ) + 1) * hermite n x) :=
  Hermite.ladder

end HermiteSobolev
