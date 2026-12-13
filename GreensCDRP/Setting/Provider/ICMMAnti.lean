module

public import GreensCDRP.Frozen.Assumptions.ICMM
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-!
# ICMMAnti

txt:icmm-anti@315 (arXiv:2208.11255v3, line 315): ICMM(q) ⊆ ICMM(p) for 0 ≤ p < q < ∞.
A new statement from prose.
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

 theorem icmm_subset_icmm_of_lt :
    ∀ p q : ℝ≥0, p < q → icmm q ⊆ icmm p := by
  intro p q hpq m hm
  refine ⟨hm.1, hm.2.1, ?_⟩
  intro a ha
  have hpow (x : ℝ) : |x| ^ (p : ℝ) ≤ 1 + |x| ^ (q : ℝ) := by
    by_cases hx : |x| ≤ 1
    · have h := Real.rpow_le_one (abs_nonneg x) hx p.coe_nonneg
      have hq := Real.rpow_nonneg (abs_nonneg x) (q : ℝ)
      linarith
    · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx)
        (show (p : ℝ) ≤ (q : ℝ) from le_of_lt (NNReal.coe_lt_coe.mpr hpq))
      linarith
  have hpoint (z w : ℝ) :
      ENNReal.ofReal (Real.exp (-(a * (w - z) ^ 2)) *
        (1 + |w| ^ (p : ℝ) + |z| ^ (p : ℝ))) ≤
      (3 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(a * (w - z) ^ 2)) *
        (1 + |w| ^ (q : ℝ) + |z| ^ (q : ℝ))) := by
    have hw := hpow w
    have hz := hpow z
    have hwq := Real.rpow_nonneg (abs_nonneg w) (q : ℝ)
    have hzq := Real.rpow_nonneg (abs_nonneg z) (q : ℝ)
    have he := (Real.exp_pos (-(a * (w - z) ^ 2))).le
    have hb : 1 + |w| ^ (p : ℝ) + |z| ^ (p : ℝ) ≤
        3 * (1 + |w| ^ (q : ℝ) + |z| ^ (q : ℝ)) := by linarith
    calc
      _ ≤ ENNReal.ofReal (3 * (Real.exp (-(a * (w - z) ^ 2)) *
          (1 + |w| ^ (q : ℝ) + |z| ^ (q : ℝ)))) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hb he])
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hbound := lintegral_mono (μ := m.2) (fun z =>
    lintegral_mono (μ := m.1) (fun w => hpoint z w))
  simp_rw [lintegral_const_mul' (3 : ℝ≥0∞) _ (by norm_num)] at hbound
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top (by norm_num) (hm.2.2 a ha))

end GreensCDRP.Provider
