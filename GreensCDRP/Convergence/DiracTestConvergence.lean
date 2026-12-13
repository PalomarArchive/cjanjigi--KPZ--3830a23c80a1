module

public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.ICM
import GaussianAnalysis.HeatKernel.PolynomialGaussianWeight
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Moving Dirac test measures

Dirac measures at converging positions converge vaguely. The weighted Gaussian moment
constraint for moving Dirac tests in `thm:jcont`(ii) is uniform on a fixed spatial window,
as required by `prop:conv`(i), arXiv:2208.11255v3, lines 1556–1560.
-/

public section

namespace GreensCDRP

open Filter MeasureTheory Topology
open scoped ENNReal

theorem tendstoVaguely_dirac {xn : ℕ → ℝ} {x : ℝ} (hx : Tendsto xn atTop (𝓝 x)) :
    TendstoVaguely (fun n => Measure.dirac (xn n)) (Measure.dirac x) := by
  refine ⟨inferInstance, fun _ => inferInstance, fun φ hφ _ => ?_⟩
  refine ⟨fun _ => integrable_dirac (by simp), integrable_dirac (by simp), ?_⟩
  simp only [integral_dirac]
  exact hφ.continuousAt.tendsto.comp hx

theorem exists_dirac_test_weight_le {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |x| ≤ M → ∀ y : ℝ,
      (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) * Real.exp (-(b * (x - y) ^ 2)) ≤
        C * Real.exp (-(b / 4 * y ^ 2)) := by
  let D := 1 + (8 / (b / 2) ^ 2)
  let C := (1 + M ^ (4 : ℝ)) * Real.exp (b * M ^ 2) * D
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun x hx y => ?_⟩
  have hpoly : 1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) ≤
      (1 + M ^ (4 : ℝ)) * (1 + |y| ^ (4 : ℝ)) := by
    have hmp := Real.rpow_le_rpow (abs_nonneg x) hx (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith only [hmp, mul_nonneg (Real.rpow_nonneg hM 4)
      (Real.rpow_nonneg (abs_nonneg y) 4)]
  have hquad : y ^ 2 / 2 ≤ (x - y) ^ 2 + M ^ 2 := by
    have hx₂ : x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    nlinarith [sq_nonneg (2 * x - y)]
  have hexp : Real.exp (-(b * (x - y) ^ 2)) ≤
      Real.exp (b * M ^ 2) * Real.exp (-(b / 2 * y ^ 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hquad hb.le])
  calc
    _ ≤ ((1 + M ^ (4 : ℝ)) * (1 + |y| ^ (4 : ℝ))) *
        (Real.exp (b * M ^ 2) * Real.exp (-(b / 2 * y ^ 2))) :=
      mul_le_mul hpoly hexp (by positivity) (by positivity)
    _ = ((1 + M ^ (4 : ℝ)) * Real.exp (b * M ^ 2)) *
        ((1 + |y| ^ (4 : ℝ)) * Real.exp (-(b / 2 * y ^ 2))) := by ring
    _ ≤ ((1 + M ^ (4 : ℝ)) * Real.exp (b * M ^ 2)) *
        (D * Real.exp (-((b / 2) / 2 * y ^ 2))) :=
      mul_le_mul_of_nonneg_left (GaussianAnalysis.one_add_rpow_four_mul_exp_le (by positivity) y)
        (by positivity)
    _ = C * Real.exp (-(b / 4 * y ^ 2)) := by
      dsimp only [C]
      rw [show b / 2 / 2 = b / 4 by ring]
      ring

end GreensCDRP
end
