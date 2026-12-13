module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GreensCDRP.Analysis.ArcsinIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! The guarded parameter integral in the proof of `lem:xybd`. -/

@[expose] public section

namespace GreensCDRP.BridgeSpaceParameterIntegral

open MeasureTheory Set Filter
open scoped Topology

/-- The integral `I(α)` in `lem:xybd`, for positive duration and nonnegative parameter. -/
noncomputable def I (t : ℝ) (_ht : 0 < t) (α : ℝ) (_hα : 0 ≤ α) : ℝ :=
  t / (2 * Real.sqrt Real.pi) *
    ∫ s in Ioi (0 : ℝ), Real.exp (-α*s) / (Real.sqrt s * (1+s*t))

/-- The substitution `s = r/(t(t-r))` in `lem:xybd`, including integrability. -/
theorem substitution (t : ℝ) (ht : 0 < t) (α : ℝ) (hα : 0 ≤ α) :
    IntegrableOn (fun s : ℝ => Real.exp (-α*s) / (Real.sqrt s * (1+s*t))) (Ioi 0) ∧
    (∫ r in Ioo 0 t, Real.sqrt t / (2 * Real.sqrt Real.pi) *
      (1 / Real.sqrt (r*(t-r))) * Real.exp (-α*r/(t*(t-r)))) = I t ht α hα := by
  -- Invert the substitution and check its derivative and image.
  let f : ℝ → ℝ := fun s => s*t^2/(1+s*t)
  let f' : ℝ → ℝ := fun s => t^2/(1+s*t)^2
  have hden : ∀ s ∈ Ioi (0 : ℝ), 0 < 1+s*t := fun s hs => by
    have hs0 : 0 < s := hs
    positivity
  have hfd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt f (f' s) s := by
    intro s hs
    convert (((hasDerivAt_id s).mul_const (t^2)).div
      ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).mul_const t))
        (ne_of_gt (hden s hs))) using 1
    · rfl
    · dsimp [f']; field_simp; ring
  have hfmem : ∀ s ∈ Ioi (0 : ℝ), f s ∈ Ioo 0 t := by
    intro s hs
    have hs0 : 0 < s := hs
    constructor
    · dsimp [f]; positivity
    · dsimp [f]; rw [div_lt_iff₀ (hden s hs)]; nlinarith only [ht]
  have hfimage : f '' Ioi 0 = Ioo 0 t := by
    apply Subset.antisymm
    · rintro r ⟨s, hs, rfl⟩; exact hfmem s hs
    · intro r hr
      have htr : 0 < t-r := sub_pos.mpr hr.2
      refine ⟨r/(t*(t-r)), div_pos hr.1 (mul_pos ht htr), ?_⟩
      dsimp [f]
      field_simp [ne_of_gt ht, ne_of_gt htr]
      ring
  have hfinj : InjOn f (Ioi 0) := by
    intro s hs u hu heq
    have h := (div_eq_div_iff (ne_of_gt (hden s hs)) (ne_of_gt (hden u hu))).mp heq
    have hm : (s-u)*t^2 = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (pow_ne_zero _ (ne_of_gt ht)))
  have hnorm : ∀ s ∈ Ioi (0 : ℝ),
      |f' s| * (Real.sqrt t / (2 * Real.sqrt Real.pi) *
        (1 / Real.sqrt (f s*(t-f s))) * Real.exp (-α*f s/(t*(t-f s)))) =
      t / (2 * Real.sqrt Real.pi) *
        (Real.exp (-α*s) / (Real.sqrt s * (1+s*t))) := by
    intro s hs
    have hs0 : 0 < s := hs
    have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hsub : t-f s = t/(1+s*t) := by
      dsimp [f]; field_simp; ring
    have hroot : Real.sqrt (f s*(t-f s)) =
        t * Real.sqrt t * Real.sqrt s / (1+s*t) := by
      apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
      rw [hsub]
      dsimp [f]
      field_simp
      nlinarith only [Real.sq_sqrt ht.le, Real.sq_sqrt (le_of_lt hs)]
    have hexp : -α*f s/(t*(t-f s)) = -α*s := by
      rw [hsub]; dsimp [f]
      field_simp [ne_of_gt ht, ne_of_gt (hden s hs)]
    rw [abs_of_pos (by dsimp [f']; positivity), hroot, hexp]
    dsimp [f']
    field_simp [ne_of_gt hsqrt, ne_of_gt (Real.sqrt_pos.mpr ht),
      ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos), ne_of_gt (hden s hs), ne_of_gt ht]
  -- Dominate the time integrand by the integrable arcsine kernel.
  have hw := (GreensCDRP.Analysis.arcsinKernel_integrableOn t ht).const_mul
    (Real.sqrt t / (2 * Real.sqrt Real.pi))
  have hmeas : AEStronglyMeasurable (fun r : ℝ => Real.sqrt t / (2 * Real.sqrt Real.pi) *
      (1 / Real.sqrt (r*(t-r))) * Real.exp (-α*r/(t*(t-r)))) (volume.restrict (Ioo 0 t)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    intro r hr
    have hr0 : 0 < r := hr.1
    have htr : 0 < t-r := sub_pos.mpr hr.2
    fun_prop (disch := positivity)
  have hi : IntegrableOn (fun r : ℝ => Real.sqrt t / (2 * Real.sqrt Real.pi) *
      (1 / Real.sqrt (r*(t-r))) * Real.exp (-α*r/(t*(t-r)))) (Ioo 0 t) := by
    apply hw.mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := hr.1
    have htr : 0 < t-r := sub_pos.mpr hr.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hr0.le) (by positivity)
  have hscaled : IntegrableOn (fun s : ℝ => t / (2 * Real.sqrt Real.pi) *
      (Real.exp (-α*s) / (Real.sqrt s * (1+s*t)))) (Ioi 0) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun s hs => (hfd s hs).hasDerivWithinAt) hfinj _).mp (hfimage ▸ hi)
    exact h.congr_fun (fun s hs => by simpa only [smul_eq_mul] using hnorm s hs) measurableSet_Ioi
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (by positivity : t / (2 * Real.sqrt Real.pi) ≠ 0)) _).mp hscaled, ?_⟩
  rw [← hfimage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s hs => (hfd s hs).hasDerivWithinAt) hfinj]
  unfold I
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => by
    simpa only [smul_eq_mul] using hnorm s hs)

/-- Integrability of `I(α)` throughout its domain in `lem:xybd`. -/
theorem integrableOn_integrand (t : ℝ) (ht : 0 < t) (α : ℝ) (hα : 0 ≤ α) :
    IntegrableOn (fun s : ℝ => Real.exp (-α*s) / (Real.sqrt s * (1+s*t))) (Ioi 0) :=
  (substitution t ht α hα).1

/-- Domination at zero gives continuity of the integral in `lem:xybd` on `α ≥ 0`. -/
theorem continuousOn_integral (t : ℝ) (ht : 0 < t) :
    ContinuousOn (fun α : ℝ => t / (2 * Real.sqrt Real.pi) *
      ∫ s in Ioi (0 : ℝ), Real.exp (-α*s) / (Real.sqrt s * (1+s*t))) (Ici 0) := by
  apply ContinuousOn.const_mul _ _
  apply continuousOn_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (bound := fun s : ℝ => 1 / (Real.sqrt s * (1+s*t)))
  · intro α hα
    exact (integrableOn_integrand t ht α hα).aestronglyMeasurable
  · intro α hα
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hα0 : 0 ≤ α := hα
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα0) hs0.le)
  · simpa only [IntegrableOn, neg_zero, zero_mul, Real.exp_zero] using integrableOn_integrand t ht 0 (le_refl 0)
  · exact Eventually.of_forall (fun s => (by fun_prop :
      Continuous (fun α : ℝ => Real.exp (-α*s) / (Real.sqrt s * (1+s*t)))).continuousOn)

/-- The zero-parameter value in `lem:xybd`. -/
theorem I_zero (t : ℝ) (ht : 0 < t) : I t ht 0 (le_refl 0) = Real.sqrt (Real.pi*t)/2 := by
  rw [← (substitution t ht 0 (le_refl 0)).2]
  simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
  rw [integral_const_mul, GreensCDRP.Analysis.integral_arcsinKernel t ht,
    Real.sqrt_mul Real.pi_nonneg]
  have hp := Real.sq_sqrt Real.pi_nonneg
  field_simp
  nlinarith only [hp]

/-- The Gaussian weight used to dominate derivatives in `lem:xybd` is integrable. -/
theorem integrableOn_exp_div_sqrt (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => Real.exp (-b*s) / Real.sqrt s) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := -(1/2 : ℝ)) (p := 1) (by norm_num) (by norm_num) hb
  apply h.congr_fun _ measurableSet_Ioi
  intro s hs
  dsimp only
  rw [Real.rpow_one, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  ring

private lemma sqrt_fraction_le (t : ℝ) (ht : 0 < t) (a s : ℝ)
    (ha : 0 ≤ a) (hs : 0 < s) :
    Real.sqrt s / (a+s*t) ≤ 1/t/Real.sqrt s := by
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hden : 0 < a+s*t := by positivity
  rw [div_div, div_le_div_iff₀ hden (mul_pos ht hroot)]
  calc
    _ = t * (Real.sqrt s)^2 := by ring
    _ = t*s := by rw [Real.sq_sqrt hs.le]
    _ ≤ _ := by linarith only [ha]

/-- Differentiating `I` in `lem:xybd`; the derivative integral is also integrable. -/
theorem hasDerivAt_integral (t : ℝ) (ht : 0 < t) (α : ℝ) (hα : 0 < α) :
    IntegrableOn (fun s : ℝ => Real.sqrt s / (1+s*t) * Real.exp (-α*s)) (Ioi 0) ∧
    HasDerivAt (fun a : ℝ => t / (2 * Real.sqrt Real.pi) *
      ∫ s in Ioi (0 : ℝ), Real.exp (-a*s) / (Real.sqrt s * (1+s*t)))
      (-(t / (2 * Real.sqrt Real.pi)) *
        ∫ s in Ioi (0 : ℝ), Real.sqrt s / (1+s*t) * Real.exp (-α*s)) α := by
  -- On a neighborhood of α, use the fixed majorant with exponential rate α/2.
  have hb : 0 < α/2 := by positivity
  have hmeas : ∀ a : ℝ, AEStronglyMeasurable
      (fun s : ℝ => Real.exp (-a*s) / (Real.sqrt s * (1+s*t)))
        (volume.restrict (Ioi 0)) := by
    intro a
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := hs
    fun_prop (disch := positivity)
  have hdm : AEStronglyMeasurable
      (fun s : ℝ => -(Real.sqrt s / (1+s*t) * Real.exp (-α*s)))
        (volume.restrict (Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := hs
    fun_prop (disch := positivity)
  have hbound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ a ∈ Ioi (α/2),
      ‖-(Real.sqrt s / (1+s*t) * Real.exp (-a*s))‖ ≤
        1/t * (Real.exp (-(α/2)*s) / Real.sqrt s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro a ha
    have hs0 : 0 < s := hs
    have ha0 : α/2 < a := ha
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (1/t/Real.sqrt s) * Real.exp (-(α/2)*s) :=
        mul_le_mul (sqrt_fraction_le t ht 1 s zero_le_one hs0)
          (Real.exp_le_exp.mpr (by nlinarith only [ha0, hs0]))
          (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ a ∈ Ioi (α/2),
      HasDerivAt (fun a : ℝ => Real.exp (-a*s) / (Real.sqrt s * (1+s*t)))
        (-(Real.sqrt s / (1+s*t) * Real.exp (-a*s))) a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro a _
    have hs0 : 0 < s := hs
    convert ((((hasDerivAt_id a).neg.mul_const s).exp).div_const
      (Real.sqrt s * (1+s*t))) using 1
    · rfl
    · have hr := Real.sq_sqrt hs0.le
      simp only [Pi.neg_apply, id_eq]
      field_simp
      nlinarith only [hr]
  obtain ⟨hi, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (by linarith : α/2 < α)) (Eventually.of_forall hmeas)
    (integrableOn_integrand t ht α hα.le) hdm hbound
    ((integrableOn_exp_div_sqrt (α/2) hb).const_mul (1/t)) hdiff
  refine ⟨integrableOn_fun_neg_iff.mp hi, ?_⟩
  convert hd.const_mul (t / (2 * Real.sqrt Real.pi)) using 1
  rw [integral_neg]
  ring

/-- The substitution `u = αs` in the derivative integral of `lem:xybd`. -/
theorem derivative_substitution (t : ℝ) (ht : 0 < t) (α : ℝ) (hα : 0 < α) :
    IntegrableOn (fun u : ℝ => Real.sqrt u / (α+u*t) * Real.exp (-u)) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), Real.sqrt s / (1+s*t) * Real.exp (-α*s)) =
      1 / Real.sqrt α * ∫ u in Ioi (0 : ℝ), Real.sqrt u / (α+u*t) * Real.exp (-u) := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => Real.sqrt u / (α+u*t) * Real.exp (-u)) (volume.restrict (Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := hu
    fun_prop (disch := positivity)
  have hi : IntegrableOn
      (fun u : ℝ => Real.sqrt u / (α+u*t) * Real.exp (-u)) (Ioi 0) := by
    have hmajor : IntegrableOn (fun u : ℝ => 1/t * (Real.exp (-u) / Real.sqrt u)) (Ioi 0) := by
      simpa only [IntegrableOn, neg_mul, one_mul] using
        (integrableOn_exp_div_sqrt 1 zero_lt_one).const_mul (1/t)
    apply hmajor.mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    convert mul_le_mul_of_nonneg_right (sqrt_fraction_le t ht α u hα.le hu0)
      (Real.exp_pos (-u)).le using 1; ring
  refine ⟨hi, ?_⟩
  calc
    _ = ∫ s in Ioi (0 : ℝ), Real.sqrt α *
        (Real.sqrt (α*s) / (α+(α*s)*t) * Real.exp (-(α*s))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hs0 : 0 < s := hs
      dsimp only
      rw [Real.sqrt_mul hα.le]
      field_simp [ne_of_gt hα, ne_of_gt (by positivity : 0 < 1+s*t)]
      rw [Real.sq_sqrt hα.le]
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi
        (fun u : ℝ => Real.sqrt u / (α+u*t) * Real.exp (-u)) 0 hα]
      simp only [mul_zero, smul_eq_mul]
      have hsqrt : Real.sqrt α ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα)
      rw [← mul_assoc]
      congr 1
      field_simp [ne_of_gt hα, hsqrt]
      exact Real.sq_sqrt hα.le

/-- The half-Gamma integral appearing in `lem:xybd`. -/
theorem integral_exp_div_sqrt :
    (∫ u in Ioi (0 : ℝ), Real.exp (-u) / Real.sqrt u) = Real.sqrt Real.pi := by
  rw [← Real.Gamma_one_half_eq, Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1/2)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have he : (1/2 : ℝ)-1 = -(1/2 : ℝ) := by ring
  dsimp only
  rw [he, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  ring

/-- The derivative lower bound in `lem:xybd`, after substituting `u = αs`. -/
theorem derivative_lower_bound (t : ℝ) (ht : 0 < t) (α : ℝ) (hα : 0 < α) :
    -(1 / (2 * Real.sqrt α)) ≤ -(t / (2 * Real.sqrt Real.pi)) *
      ∫ s in Ioi (0 : ℝ), Real.sqrt s / (1+s*t) * Real.exp (-α*s) := by
  obtain ⟨hi, heq⟩ := derivative_substitution t ht α hα
  have hmajor : IntegrableOn (fun u : ℝ => 1/t * (Real.exp (-u) / Real.sqrt u)) (Ioi 0) := by
    simpa only [IntegrableOn, neg_mul, one_mul] using (integrableOn_exp_div_sqrt 1 zero_lt_one).const_mul (1/t)
  have hle : (∫ u in Ioi (0 : ℝ), Real.sqrt u / (α+u*t) * Real.exp (-u)) ≤
      1/t * Real.sqrt Real.pi := by
    rw [← integral_exp_div_sqrt, ← integral_const_mul]
    apply integral_mono_ae hi hmajor
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    convert mul_le_mul_of_nonneg_right (sqrt_fraction_le t ht α u hα.le hu0)
      (Real.exp_pos (-u)).le using 1; ring
  rw [heq]
  have hmul := mul_le_mul_of_nonpos_left hle
    (show -(t / (2 * Real.sqrt Real.pi)) * (1 / Real.sqrt α) ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  have hc : (-(t / (2 * Real.sqrt Real.pi)) * (1 / Real.sqrt α)) *
      (1/t * Real.sqrt Real.pi) = -(1 / (2 * Real.sqrt α)) := by
    field_simp
  rw [hc] at hmul
  simpa only [mul_assoc] using hmul

/-- Integrating the derivative estimate from zero gives the lower bound in `lem:xybd`. -/
theorem lower_bound (t : ℝ) (ht : 0 < t) (α : ℝ) (hα : 0 ≤ α) :
    Real.sqrt (Real.pi*t)/2 - Real.sqrt α ≤ I t ht α hα := by
  -- The primitive of `1/(2√α)` is `√α`; continuity includes the endpoint zero.
  have hc : ContinuousOn (fun a : ℝ => t / (2 * Real.sqrt Real.pi) *
      (∫ s in Ioi (0 : ℝ), Real.exp (-a*s) / (Real.sqrt s * (1+s*t))) + Real.sqrt a)
      (Ici 0) := (continuousOn_integral t ht).add Real.continuous_sqrt.continuousOn
  have hd : ∀ a ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt (fun a : ℝ => t / (2 * Real.sqrt Real.pi) *
        (∫ s in Ioi (0 : ℝ), Real.exp (-a*s) / (Real.sqrt s * (1+s*t))) + Real.sqrt a)
        (-(t / (2 * Real.sqrt Real.pi)) *
          (∫ s in Ioi (0 : ℝ), Real.sqrt s / (1+s*t) * Real.exp (-a*s)) +
            1 / (2 * Real.sqrt a)) (interior (Ici 0)) a := by
    intro a ha
    have ha0 : 0 < a := by simpa only [interior_Ici, mem_Ioi] using ha
    exact ((hasDerivAt_integral t ht a ha0).2.add
      (Real.hasDerivAt_sqrt (ne_of_gt ha0))).hasDerivWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) hc hd
    (fun a ha => by
      have ha0 : 0 < a := by simpa only [interior_Ici, mem_Ioi] using ha
      linarith only [derivative_lower_bound t ht a ha0])
  have h := hm (show (0 : ℝ) ∈ Ici 0 from le_refl 0) hα hα
  change I t ht 0 (le_refl 0) + Real.sqrt 0 ≤ I t ht α hα + Real.sqrt α at h
  rw [I_zero t ht, Real.sqrt_zero, add_zero] at h
  linarith only [h]

end GreensCDRP.BridgeSpaceParameterIntegral
end
