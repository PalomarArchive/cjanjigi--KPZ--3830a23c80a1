module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Gaussian shift estimate used in `prop:conv`, with strict slack as in E8. -/

@[expose] public section
namespace GaussianAnalysis

/-- A bounded shift preserves a polynomial Gaussian bound when the exponent has strict slack.
This is the completed-square estimate used in `prop:conv` (D6 / E8). -/
theorem exists_shifted_gaussian_weight_bound
    (p a c R : ℝ) (hp : 0 ≤ p) (hac : a < c) (hc : 0 < c) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u v : ℝ), |v| ≤ R →
      (1 + |u| ^ p + |v| ^ p) * Real.exp (-(c * (u-v)^2)) ≤
        C * ((1 + |u| ^ p) * Real.exp (-(a*u^2))) := by
  let K := c ^ 2 * R ^ 2 / (c - a)
  have hd : 0 < c - a := sub_pos.mpr hac
  have hRp : 0 ≤ R ^ p := Real.rpow_nonneg hR p
  refine ⟨(1 + R ^ p) * Real.exp K, by positivity, ?_⟩
  intro u v hv
  -- Bound the power of the coordinate confined to the fixed interval.
  have hvp : |v| ^ p ≤ R ^ p := Real.rpow_le_rpow (abs_nonneg v) hv hp
  have hup : 0 ≤ |u| ^ p := Real.rpow_nonneg (abs_nonneg u) p
  have hpoly : 1 + |u| ^ p + |v| ^ p ≤ (1 + R ^ p) * (1 + |u| ^ p) := by
    nlinarith [mul_nonneg hRp hup]
  -- Complete the square using the strictly positive slack c-a.
  have hv2 : v ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_abs v, abs_nonneg v]
  have hK : K * (c-a) = c ^ 2 * R ^ 2 := by
    dsimp [K]
    exact div_mul_cancel₀ _ hd.ne'
  have hexp : -(c * (u-v)^2) ≤ K + -(a*u^2) := by
    have hs := sq_nonneg ((c-a)*u-c*v)
    have hb : c ^ 2 * v ^ 2 ≤ c ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hv2 (sq_nonneg c)
    have hn : 0 ≤ c * v ^ 2 * (c-a) := by positivity
    nlinarith
  have he : Real.exp (-(c * (u-v)^2)) ≤ Real.exp K * Real.exp (-(a*u^2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp
  calc
    _ ≤ ((1 + R ^ p) * (1 + |u| ^ p)) *
        (Real.exp K * Real.exp (-(a*u^2))) :=
      mul_le_mul hpoly he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end GaussianAnalysis
