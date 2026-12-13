module

public import GreensCDRP.Frozen.Assumptions.ICMM
public import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

namespace GreensCDRP

namespace Provider

open MeasureTheory
open scoped ENNReal NNReal

private theorem dirac_icm (x : ℝ) : Measure.dirac x ∈ icm := by
  constructor
  · exact Measure.dirac_ne_zero
  · intro a _ha
    rw [lintegral_dirac]
    exact ENNReal.ofReal_lt_top

private theorem weighted_bound (a y w : ℝ) (ha : 0 < a) (p : ℝ≥0) :
    Real.exp (-(a * (w - y) ^ 2)) * (1 + |w| ^ (p : ℝ) + |y| ^ (p : ℝ)) ≤
      (Real.exp (a * y ^ 2 + (p : ℝ) ^ 2 / a) * (2 + |y| ^ (p : ℝ))) *
        Real.exp (-((a / 4) * w ^ 2)) := by
  have hp : 0 ≤ (p : ℝ) := p.property
  have hd : a * ((p : ℝ) ^ 2 / a) = (p : ℝ) ^ 2 := mul_div_cancel₀ _ ha.ne'
  have hc : 0 ≤ (p : ℝ) ^ 2 / a := div_nonneg (sq_nonneg _) ha.le
  have hw : |w| ^ (p : ℝ) ≤ Real.exp ((a / 4) * w ^ 2 + (p : ℝ) ^ 2 / a) := by
    apply (le_abs_self _).trans
    apply (Real.abs_rpow_le_exp_log_mul _ _).trans
    apply Real.exp_le_exp.mpr
    have hl := mul_le_mul_of_nonneg_right (Real.log_le_self (abs_nonneg w)) hp
    have hs := sq_nonneg (a * |w| - 2 * (p : ℝ))
    simp only [sub_sq, mul_pow, sq_abs] at hs
    have hquad : 0 ≤ a * ((a / 4) * w ^ 2 + (p : ℝ) ^ 2 / a - (p : ℝ) * |w|) := by
      nlinarith only [hs, hd]
    have hcore := nonneg_of_mul_nonneg_right hquad ha
    linarith only [hl, hcore]
  have he : 1 ≤ Real.exp ((a / 4) * w ^ 2 + (p : ℝ) ^ 2 / a) := by
    have hn : 0 ≤ (a / 4) * w ^ 2 + (p : ℝ) ^ 2 / a := by positivity
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hn
  have hy : 0 ≤ |y| ^ (p : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hweight : 1 + |w| ^ (p : ℝ) + |y| ^ (p : ℝ) ≤
      (2 + |y| ^ (p : ℝ)) * Real.exp ((a / 4) * w ^ 2 + (p : ℝ) ^ 2 / a) := by
    have := mul_le_mul_of_nonneg_left he hy
    nlinarith
  apply (mul_le_mul_of_nonneg_left hweight (Real.exp_pos _).le).trans
  rw [← mul_assoc, mul_comm (Real.exp _) (2 + |y| ^ (p : ℝ)), mul_assoc,
    ← Real.exp_add]
  rw [mul_comm (Real.exp (a * y ^ 2 + (p : ℝ) ^ 2 / a)) (2 + |y| ^ (p : ℝ)),
    mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hs := mul_nonneg ha.le (sq_nonneg (w - 2 * y))
  nlinarith

private theorem weighted_finite (μ : Measure ℝ) (hμ : μ ∈ icm)
    (y : ℝ) (p : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    (∫⁻ w : ℝ, ENNReal.ofReal (Real.exp (-(a * (w - y) ^ 2)) *
      (1 + |w| ^ (p : ℝ) + |y| ^ (p : ℝ))) ∂μ) < ∞ := by
  let C := Real.exp (a * y ^ 2 + (p : ℝ) ^ 2 / a) * (2 + |y| ^ (p : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∫⁻ w : ℝ, ENNReal.ofReal C *
        ENNReal.ofReal (Real.exp (-((a / 4) * w ^ 2))) ∂μ := by
      apply lintegral_mono
      intro w
      dsimp only
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (weighted_bound a y w ha p)
    _ = ENNReal.ofReal C * (∫⁻ w : ℝ,
        ENNReal.ofReal (Real.exp (-((a / 4) * w ^ 2))) ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμ.2 (a / 4) (by positivity))

theorem dirac_endpoints_mem_icmm :
    ∀ x y : ℝ, ∀ μ ζ : Measure ℝ, μ ∈ icm → ζ ∈ icm → ∀ p : ℝ≥0,
      (ζ, Measure.dirac y) ∈ icmm p ∧ (Measure.dirac x, μ) ∈ icmm p := by
  intro x y μ ζ hμ hζ p
  constructor
  · refine ⟨hζ, dirac_icm y, ?_⟩
    intro a ha
    rw [lintegral_dirac]
    exact weighted_finite ζ hζ y p a ha
  · refine ⟨dirac_icm x, hμ, ?_⟩
    intro a ha
    simp_rw [lintegral_dirac]
    have hswap : ∀ z : ℝ,
        Real.exp (-(a * (x - z) ^ 2)) * (1 + |x| ^ (p : ℝ) + |z| ^ (p : ℝ)) =
        Real.exp (-(a * (z - x) ^ 2)) * (1 + |z| ^ (p : ℝ) + |x| ^ (p : ℝ)) := by
      intro z
      rw [show (x - z) ^ 2 = (z - x) ^ 2 by ring]
      congr 1
      ring
    simp_rw [hswap]
    exact weighted_finite μ hμ x p a ha

end Provider

end GreensCDRP
