module

public import HermiteSobolev.Frozen.Hermite.Hermite
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Gaussian monomials in the Hermite span

The creation operator replaces a polynomial factor by `2Xq - q'`.
Its degree and leading coefficient give triangular elimination, as used for
Hermite completeness in `sec:WNsetting`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HermiteSobolev

private def creationPolynomial : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => Polynomial.C 2 * Polynomial.X * creationPolynomial n -
      (creationPolynomial n).derivative

private theorem creationPolynomial_coeff_above (n j : ℕ) (hj : n < j) :
    (creationPolynomial n).coeff j = 0 := by
  induction n generalizing j with
  | zero =>
    simpa only [creationPolynomial, Polynomial.coeff_one] using
      (ite_eq_right (show j ≠ 0 by omega) : (if j = 0 then (1 : ℝ) else 0) = 0)
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [creationPolynomial, Polynomial.coeff_sub, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      rw [ih j (by omega), ih (j + 1 + 1) (by omega)]
      ring

private theorem creationPolynomial_coeff_self (n : ℕ) :
    (creationPolynomial n).coeff n = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [creationPolynomial]
  | succ n ih =>
    simp only [creationPolynomial, Polynomial.coeff_sub, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    rw [ih, creationPolynomial_coeff_above n (n + 1 + 1) (by omega)]
    simp only [zero_mul, sub_zero, pow_succ']

private theorem creationPolynomial_degree (n : ℕ) :
    (creationPolynomial n).degree = n := by
  apply Polynomial.degree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.degree_le_iff_coeff_zero]
    intro j hj
    exact creationPolynomial_coeff_above n j (by exact_mod_cast hj)
  · rw [creationPolynomial_coeff_self]
    exact pow_ne_zero _ (by norm_num)

private theorem creation_iterate (n : ℕ) :
    ((fun f : ℝ → ℝ => fun y => y * f y - deriv f y)^[n])
        groundHermite =
      fun x => (creationPolynomial n).eval x * groundHermite x := by
  unfold groundHermite
  induction n with
  | zero => simp [creationPolynomial]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    -- The product and chain rules give the polynomial creation recurrence.
    rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
    simp only [creationPolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.deriv]
    rw [deriv_const_mul _ (by fun_prop), deriv_exp (by fun_prop)]
    simp
    ring

/-- Gaussian monomials belong to the Hermite span by triangular elimination
(the completeness input cited in `sec:WNsetting`). -/
theorem gaussian_monomial_mem_hermite_span (k : ℕ) :
    (fun x : ℝ => x ^ k * groundHermite x) ∈
      Submodule.span ℝ (Set.range hermite) := by
  let V := Submodule.span ℝ (Set.range hermite)
  let T : Polynomial ℝ →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun p x => p.eval x * groundHermite x
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp [Polynomial.eval_smul, mul_assoc] }
  -- Each creation polynomial times the Gaussian is a nonzero scalar multiple of hermite n.
  have hmem (n : ℕ) : T (creationPolynomial n) ∈ V := by
    have hc : Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ) ≠ 0 := by
      apply mul_ne_zero
      · exact ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      · exact ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast n.factorial_pos))
    have heq : T (creationPolynomial n) =
        (Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ)) • hermite n := by
      ext x
      rw [Pi.smul_apply, smul_eq_mul, hermite, creation_iterate]
      exact (mul_inv_cancel_left₀ hc _).symm
    rw [heq]
    exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self n))
  -- The degree-n polynomials have leading coefficient 2^n. Triangular elimination
  -- (the strong degree induction in Sequence.span) spans the polynomial ring.
  let S : Polynomial.Sequence ℝ := ⟨creationPolynomial, creationPolynomial_degree⟩
  have hspan : Submodule.span ℝ (Set.range creationPolynomial) = ⊤ := by
    apply S.span
    intro n
    apply isUnit_iff_ne_zero.2
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some
      (creationPolynomial_degree n), creationPolynomial_coeff_self]
    exact pow_ne_zero _ (by norm_num)
  have hle : Submodule.span ℝ (Set.range creationPolynomial) ≤ V.comap T := by
    apply Submodule.span_le.2
    rintro _ ⟨n, rfl⟩
    exact hmem n
  have hpoly : Polynomial.X ^ k ∈ V.comap T := by
    apply hle
    rw [hspan]
    trivial
  simpa only [Submodule.mem_comap, T, LinearMap.coe_mk, AddHom.coe_mk,
    Polynomial.eval_pow, Polynomial.eval_X] using hpoly


end HermiteSobolev
