module

public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GreensCDRP.Convergence.ICMGaussianBound
import Mathlib.Tactic

/-! # Polynomial Gaussian bounds for converging ICM data -/

public section
namespace GreensCDRP
open Filter MeasureTheory Topology
open scoped ENNReal

/-- Gaussian slack absorbs any nonnegative polynomial power, as used in `thm:polyreg`. -/
private theorem polynomial_gauss_le (p a : ℝ) (hp : 0 ≤ p) (ha : 0 < a) (u : ℝ) :
    (1 + |u| ^ p) * Real.exp (-(a * u ^ 2)) ≤
      (2 * Real.exp (p ^ 2 / (2 * a))) * Real.exp (-(a / 2 * u ^ 2)) := by
  have hr : |u| ^ p ≤ Real.exp (p * |u|) := by
    calc
      |u| ^ p ≤ abs (|u| ^ p) := le_abs_self _
      _ ≤ Real.exp (Real.log |u| * p) := Real.abs_rpow_le_exp_log_mul _ _
      _ ≤ Real.exp (p * |u|) := Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right (Real.log_le_self (abs_nonneg u)) hp])
  have h1 : 1 ≤ Real.exp (p * |u|) := Real.one_le_exp (mul_nonneg hp (abs_nonneg u))
  have hs : p * |u| - a * u ^ 2 ≤ p ^ 2 / (2 * a) - a / 2 * u ^ 2 := by
    have hsq := sq_nonneg (a * |u| - p)
    rw [sub_sq, mul_pow, sq_abs] at hsq
    have hdiv : (p ^ 2 / (2 * a)) * (2 * a) = p ^ 2 := div_mul_cancel₀ _ (by positivity)
    have hb : p * |u| ≤ p ^ 2 / (2 * a) + a / 2 * u ^ 2 := by
      apply (mul_le_mul_iff_right₀ (show 0 < 2 * a by positivity)).mp
      nlinarith only [hsq, hdiv]
    linarith only [hb]
  calc
    (1 + |u| ^ p) * Real.exp (-(a * u ^ 2)) ≤
        (2 * Real.exp (p * |u|)) * Real.exp (-(a * u ^ 2)) := by gcongr; linarith
    _ = 2 * Real.exp (p * |u| - a * u ^ 2) := by rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ 2 * Real.exp (p ^ 2 / (2 * a) - a / 2 * u ^ 2) := by gcongr
    _ = (2 * Real.exp (p ^ 2 / (2 * a))) * Real.exp (-(a / 2 * u ^ 2)) := by
      rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]

/-- Convergence in ICM bounds polynomial Gaussian moments uniformly (`thm:polyreg` (i–ii)). -/
theorem iSup_lintegral_polynomial_gauss_lt_top_of_tendsto_icm
    (μn : ℕ → ↥icm) (μ : ↥icm)
    (hμ : Tendsto μn atTop (@nhds ↥icm (TopologicalSpace.induced
      (fun m : ↥icm => (⟨m.1, Or.inl m.2⟩ : ↥(icm ∪ {0}))) icmTopology) μ))
    (p a : ℝ) (hp : 0 ≤ p) (ha : 0 < a) :
    (⨆ n : ℕ, ∫⁻ u, ENNReal.ofReal
      ((1 + |u| ^ p) * Real.exp (-(a * u ^ 2))) ∂(μn n).1) < ∞ := by
  -- Use the accepted Gaussian bound at the smaller exponent.
  have hgauss := iSup_lintegral_gauss_lt_top_of_tendsto_icm hμ (a / 2) (by positivity)
  let C := ENNReal.ofReal (2 * Real.exp (p ^ 2 / (2 * a)))
  -- Absorb the polynomial, then integrate and take the supremum.
  have hbound (n : ℕ) : (∫⁻ u, ENNReal.ofReal
      ((1 + |u| ^ p) * Real.exp (-(a * u ^ 2))) ∂(μn n).1) ≤
      C * (⨆ n : ℕ, ∫⁻ u, ENNReal.ofReal (Real.exp (-(a / 2 * u ^ 2))) ∂(μn n).1) := by
    calc
      _ ≤ ∫⁻ u, C * ENNReal.ofReal (Real.exp (-(a / 2 * u ^ 2))) ∂(μn n).1 :=
        lintegral_mono (fun u => by
          simpa only [C, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp (p ^ 2 / (2 * a)))]
            using ENNReal.ofReal_le_ofReal (polynomial_gauss_le p a hp ha u))
      _ = C * ∫⁻ u, ENNReal.ofReal (Real.exp (-(a / 2 * u ^ 2))) ∂(μn n).1 :=
        lintegral_const_mul C (by fun_prop)
      _ ≤ _ := by
        gcongr
        exact le_iSup (fun n : ℕ =>
          ∫⁻ u, ENNReal.ofReal (Real.exp (-(a / 2 * u ^ 2))) ∂(μn n).1) n
  exact (iSup_le hbound).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgauss)

end GreensCDRP
end
