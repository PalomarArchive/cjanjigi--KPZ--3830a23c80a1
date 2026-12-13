module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

/-!
# Arcsine evaluation of the beta integral

The reciprocal square-root kernel is integrable on `(0,t)` and has integral `π`.
These evaluations supply the time integrals in `lem:int1`, `lem:int3`, and `lem:int4bd`.
-/

@[expose] public section

noncomputable section

namespace GreensCDRP.Analysis

open MeasureTheory

private def arcsinPrimitive (t : ℝ) : ℝ → ℝ :=
  Real.arcsin ∘ fun r => r * (2 / t) - 1

private lemma arcsinPrimitive_continuous (t : ℝ) (_ht : 0 < t) :
    ContinuousOn (arcsinPrimitive t) (Set.Icc 0 t) := by
  unfold arcsinPrimitive
  fun_prop

private lemma arcsinPrimitive_deriv (t : ℝ) (ht : 0 < t) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 t) :
    HasDerivAt (arcsinPrimitive t) (1 / Real.sqrt (r * (t - r))) r := by
  have hr0 : 0 < r := hr.1
  have htr : 0 < t - r := sub_pos.mpr hr.2
  have hratio : r * (2 / t) = 2 * (r / t) := by ring
  have hratio_pos : 0 < r / t := div_pos hr0 ht
  have hratio_lt : r / t < 1 := (div_lt_one ht).2 hr.2
  have harglo : -1 < r * (2 / t) - 1 := by
    rw [hratio]
    linarith
  have harghi : r * (2 / t) - 1 < 1 := by
    rw [hratio]
    linarith
  have hargm : r * (2 / t) - 1 ≠ -1 := ne_of_gt harglo
  have hargp : r * (2 / t) - 1 ≠ 1 := ne_of_lt harghi
  have hinner : HasDerivAt (fun y : ℝ => y * (2 / t) - 1) (2 / t) r := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id r).mul_const (2 / t)).sub_const 1)
  have hargderiv := (Real.hasDerivAt_arcsin hargm hargp).comp r hinner
  have hsquare : 1 - (r * (2 / t) - 1) ^ 2 = (2 / t) ^ 2 * (r * (t - r)) := by
    field_simp [ne_of_gt ht]
    ring
  have hsqrt : Real.sqrt (1 - (r * (2 / t) - 1) ^ 2) =
      (2 / t) * Real.sqrt (r * (t - r)) := by
    rw [hsquare, Real.sqrt_mul (sq_nonneg (2 / t)),
      Real.sqrt_sq (le_of_lt (div_pos (by norm_num) ht))]
  have hkernel :
      (1 / Real.sqrt (1 - (r * (2 / t) - 1) ^ 2)) * (2 / t) =
        1 / Real.sqrt (r * (t - r)) := by
    rw [hsqrt]
    have hs : Real.sqrt (r * (t - r)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (mul_pos hr0 htr))
    have ht' : (2 / t) ≠ 0 := ne_of_gt (div_pos (by norm_num) ht)
    field_simp [hs, ht']
  change HasDerivAt (arcsinPrimitive t)
    (1 / Real.sqrt (1 - (r * (2 / t) - 1) ^ 2) * (2 / t)) r at hargderiv
  rw [hkernel] at hargderiv
  exact hargderiv

/-- The reciprocal square-root kernel in `lem:int1` is integrable on its full time interval. -/
theorem arcsinKernel_integrableOn (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun r => 1 / Real.sqrt (r * (t - r))) (Set.Ioo 0 t) := by
  have hintoc : IntegrableOn (fun r => 1 / Real.sqrt (r * (t - r))) (Set.Ioc 0 t) := by
    apply intervalIntegral.integrableOn_deriv_of_nonneg
      (g := arcsinPrimitive t) (g' := fun r => 1 / Real.sqrt (r * (t - r)))
    · exact arcsinPrimitive_continuous t ht
    · intro r hr
      exact arcsinPrimitive_deriv t ht ⟨hr.1, hr.2⟩
    · intro r hr
      have hr0 : 0 < r := hr.1
      have htr : 0 < t - r := sub_pos.mpr hr.2
      positivity
  exact (integrableOn_Ioc_iff_integrableOn_Ioo).mp hintoc

/-- The arcsine primitive evaluates the time integral in `lem:int1` as `π`. -/
theorem integral_arcsinKernel (t : ℝ) (ht : 0 < t) :
    ∫ r in Set.Ioo 0 t, 1 / Real.sqrt (r * (t - r)) = Real.pi := by
  rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le ht.le]
  have hderiv : ∀ r ∈ Set.Ioo 0 t,
      HasDerivAt (arcsinPrimitive t) (1 / Real.sqrt (r * (t - r))) r :=
    fun r hr => arcsinPrimitive_deriv t ht hr
  -- Reuse integrability; adding the endpoint does not change the Lebesgue integral.
  have hint : IntervalIntegrable (fun r => 1 / Real.sqrt (r * (t - r))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact arcsinKernel_integrableOn t ht
  -- Apply the fundamental theorem and evaluate the primitive at both endpoints.
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    (arcsinPrimitive_continuous t ht) hderiv hint]
  have hzero : arcsinPrimitive t 0 = -Real.pi / 2 := by
    simp [arcsinPrimitive]
    ring
  have hone : arcsinPrimitive t t = Real.pi / 2 := by
    have ht0 : t ≠ 0 := ne_of_gt ht
    have harg : t * (2 / t) - 1 = 1 := by
      field_simp [ht0]
      norm_num
    simp [arcsinPrimitive, harg]
  rw [hone, hzero]
  ring

private lemma arcsinPrimitive_deriv_le (s t : ℝ) (hs : 0 < s) (hst : t < s)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 t) :
    HasDerivAt (arcsinPrimitive s) (1 / Real.sqrt (r * (s - r))) r := by
  have hrs : r < s := lt_trans hr.2 hst
  exact arcsinPrimitive_deriv s hs ⟨hr.1, hrs⟩

/-- The truncated reciprocal square-root kernel in `lem:int3` is integrable. -/
theorem arcsinKernel_integrableOn_le (s t : ℝ) (ht : 0 < t) (hst : t < s) :
    IntegrableOn (fun r => 1 / Real.sqrt (r * (s - r))) (Set.Ioo 0 t) := by
  have hintoc : IntegrableOn (fun r => 1 / Real.sqrt (r * (s - r))) (Set.Ioc 0 t) := by
    apply intervalIntegral.integrableOn_deriv_of_nonneg
      (g := arcsinPrimitive s) (g' := fun r => 1 / Real.sqrt (r * (s - r)))
    · exact (arcsinPrimitive_continuous s (lt_trans ht hst)).mono
        (Set.Icc_subset_Icc (le_refl 0) hst.le)
    · intro r hr
      exact arcsinPrimitive_deriv_le s t (lt_trans ht hst) hst ⟨hr.1, hr.2⟩
    · intro r hr
      have hr0 : 0 < r := hr.1
      have hrs : r < s := lt_trans hr.2 hst
      have hrs0 : 0 < s - r := sub_pos.mpr hrs
      positivity
  exact (integrableOn_Ioc_iff_integrableOn_Ioo).mp hintoc

/-- The arcsine primitive evaluates the truncated time integral in `lem:int3`.
Reflection gives the corresponding tail integral in `lem:int4bd`. -/
theorem integral_arcsinKernel_le (s t : ℝ) (ht : 0 < t) (hst : t < s) :
    ∫ r in Set.Ioo 0 t, 1 / Real.sqrt (r * (s - r)) =
      Real.arcsin (2 * t / s - 1) + Real.pi / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le ht.le]
  have hderiv : ∀ r ∈ Set.Ioo 0 t,
      HasDerivAt (arcsinPrimitive s) (1 / Real.sqrt (r * (s - r))) r :=
    fun r hr => arcsinPrimitive_deriv_le s t (lt_trans ht hst) hst hr
  -- Reuse the truncated integrability result with the interval convention for FTC.
  have hint : IntervalIntegrable (fun r => 1 / Real.sqrt (r * (s - r))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact arcsinKernel_integrableOn_le s t ht hst
  -- Apply the same primitive on the shorter interval and evaluate its endpoints.
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    ((arcsinPrimitive_continuous s (lt_trans ht hst)).mono
      (Set.Icc_subset_Icc (le_refl 0) hst.le)) hderiv hint]
  have hzero : arcsinPrimitive s 0 = -Real.pi / 2 := by
    simp [arcsinPrimitive]
    ring
  have htop : arcsinPrimitive s t = Real.arcsin (2 * t / s - 1) := by
    simp only [arcsinPrimitive, Function.comp_apply]
    congr 1
    field_simp [ne_of_gt (lt_trans ht hst)]
  rw [htop, hzero]
  ring

end GreensCDRP.Analysis

end
