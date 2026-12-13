module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Gaussian Schwartz representatives

Polynomial derivatives and Gaussian decay give the ground-state Schwartz
representative used in `sec:WNsetting`.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace HermiteSobolev

private theorem gaussian_monomial_bound (a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ m * Real.exp (-a * x ^ 2) ≤ C := by
  -- Gaussian decay dominates every power of the absolute value.
  have ht : Tendsto (fun t : ℝ => t ^ m * Real.exp (-a * t ^ 2))
      atTop (𝓝 0) := by
    have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha (m : ℝ)).trans_tendsto
      (Real.tendsto_exp_atBot.comp (by
        exact tendsto_const_mul_atBot_of_neg (by norm_num) |>.mpr tendsto_id))
    simpa only [Real.rpow_natCast] using h
  let f : ZeroAtInftyContinuousMap ℝ ℝ :=
    { toFun := fun x => ‖x‖ ^ m * Real.exp (-a * x ^ 2)
      continuous_toFun := by fun_prop
      zero_at_infty' := by
        convert ht.comp (tendsto_norm_cocompact_atTop (E := ℝ)) using 1
        simp only [Function.comp_def, Real.norm_eq_abs, sq_abs] }
  exact ⟨‖f.toBCF‖, fun x =>
    (le_abs_self (f x)).trans (f.toBCF.norm_coe_le_norm x)⟩

private theorem gaussian_polynomial_bound (a : ℝ) (ha : 0 < a)
    (p : Polynomial ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖p.eval x * Real.exp (-a * x ^ 2)‖ ≤ C := by
  -- Expand the polynomial; each monomial has a Gaussian bound.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : ℝ,
      ‖x‖ ^ k * ‖p.eval x‖ * Real.exp (-a * x ^ 2) ≤ C := by
    classical
    choose C hC using fun i : ℕ => gaussian_monomial_bound a ha (k + i)
    refine ⟨∑ i ∈ p.support, ‖p.coeff i‖ * C i, fun x => ?_⟩
    calc
      _ ≤ ‖x‖ ^ k * (∑ i ∈ p.support, ‖p.coeff i * x ^ i‖) *
          Real.exp (-a * x ^ 2) := by
        gcongr
        rw [Polynomial.eval_eq_sum]
        exact norm_sum_le _ _
      _ = ∑ i ∈ p.support, ‖p.coeff i‖ *
          (‖x‖ ^ (k + i) * Real.exp (-a * x ^ 2)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, norm_mul, norm_pow, pow_add]
        congr 1
        ext i
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hC i x) (norm_nonneg _)
  refine ⟨C, fun x => ?_⟩
  simpa only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
    using hC x

private theorem gaussian_derivatives (a : ℝ) (n : ℕ) :
    ∃ p : Polynomial ℝ, ∀ x,
      iteratedDeriv n (fun y : ℝ => Real.exp (-a * y ^ 2)) x =
        p.eval x * Real.exp (-a * x ^ 2) := by
  -- Differentiation preserves the polynomial-times-Gaussian form.
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.derivative + p * (Polynomial.C (-2 * a) * Polynomial.X), fun x => ?_⟩
    rw [iteratedDeriv_succ, funext hp, deriv_fun_mul (by fun_prop) (by fun_prop)]
    simp only [Polynomial.deriv, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [deriv_exp (by fun_prop)]
    simp
    ring

/-- The Gaussian has a unique Schwartz representative (`sec:WNsetting`). -/
theorem exists_unique_gaussian_schwartz (a : ℝ) (ha : 0 < a) :
    ∃! g : SchwartzMap ℝ ℝ,
      ∀ x, g x = Real.exp (-a * x ^ 2) := by
  -- Smoothness and the polynomial derivative bounds construct the representative.
  let g : SchwartzMap ℝ ℝ :=
    { toFun := fun x => Real.exp (-a * x ^ 2)
      smooth' := by fun_prop
      decay' := by
        intro k n
        obtain ⟨p, hp⟩ := gaussian_derivatives a n
        obtain ⟨C, hC⟩ := gaussian_polynomial_bound a ha p k
        refine ⟨C, fun x => ?_⟩
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp]
        exact hC x }
  -- Pointwise equality determines a Schwartz map.
  exact ⟨g, fun _ => rfl, fun h hh => SchwartzMap.ext fun x => hh x⟩

end HermiteSobolev
