module

public import GreensCDRP.Analysis.MomentIntegralGronwall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Run 071 item mom_M5b: quantitative bridge Volterra bound

Calibration: a complete proof of the interface, with no message at the same module path.

Origin: Run 074 intake audit IMb
-/

open MeasureTheory

public section

namespace GreensCDRP

/-- `∫₀ˢ (s - r)^{-1/2} dr = 2 √s`. -/
private theorem kernel_sub_integral_calib (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun r => 1 / Real.sqrt (s - r)) (Set.Ioo 0 s) ∧
      ∫ r in Set.Ioo 0 s, 1 / Real.sqrt (s - r) = 2 * Real.sqrt s := by
  have hcont : ContinuousOn (fun r : ℝ => -2 * Real.sqrt (s - r)) (Set.Icc 0 s) :=
    (continuous_const.mul (continuous_const.sub continuous_id').sqrt).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 s,
      HasDerivAt (fun r : ℝ => -2 * Real.sqrt (s - r)) (1 / Real.sqrt (s - x)) x := by
    intro x hx
    have hpos : 0 < s - x := sub_pos.mpr hx.2
    have h1 : HasDerivAt (fun r : ℝ => s - r) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub s
    have h2 := HasDerivAt.const_mul (-2) (h1.sqrt hpos.ne')
    convert h2 using 1
    ring
  have hnonneg : ∀ x ∈ Set.Ioo 0 s, 0 ≤ 1 / Real.sqrt (s - x) := fun x _ => by positivity
  have hintoc : IntegrableOn (fun r => 1 / Real.sqrt (s - r)) (Set.Ioc 0 s) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnonneg
  have hint : IntervalIntegrable (fun r => 1 / Real.sqrt (s - r)) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr hintoc
  refine ⟨(integrableOn_Ioc_iff_integrableOn_Ioo).mp hintoc, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hcont hderiv hint,
    sub_self, Real.sqrt_zero, sub_zero]
  ring

/-- The half-convolution square on a shifted interval. -/
private theorem shifted_half_kernel_calib (u s : ℝ) (hus : u < s) :
    IntegrableOn (fun r => (1 / Real.sqrt (s - r)) * (1 / Real.sqrt (r - u))) (Set.Ioo u s) ∧
      ∫ r in Set.Ioo u s, (1 / Real.sqrt (s - r)) * (1 / Real.sqrt (r - u)) = Real.pi := by
  obtain ⟨hint0, hval0⟩ := integrableOn_integral_half_kernel (s - u) (sub_pos.mpr hus)
  have hmp : MeasurePreserving (fun x : ℝ => x + u) volume volume :=
    measurePreserving_add_right volume u
  have hemb : MeasurableEmbedding (fun x : ℝ => x + u) := measurableEmbedding_addRight u
  have hpre : (fun x : ℝ => x + u) ⁻¹' Set.Ioo u s = Set.Ioo 0 (s - u) := by
    rw [Set.preimage_add_const_Ioo, sub_self]
  have hfun : Set.EqOn
      ((fun r => (1 / Real.sqrt (s - r)) * (1 / Real.sqrt (r - u))) ∘ fun x : ℝ => x + u)
      (fun x => (1 / Real.sqrt (s - u - x)) * (1 / Real.sqrt x)) (Set.Ioo 0 (s - u)) := by
    intro x _
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [show s - (x + u) = s - u - x by ring]
  constructor
  · rw [← hmp.integrableOn_comp_preimage hemb, hpre]
    exact (integrableOn_congr_fun hfun measurableSet_Ioo).mpr hint0
  · rw [← hmp.setIntegral_preimage_emb hemb, hpre]
    exact (setIntegral_congr_fun measurableSet_Ioo hfun).trans hval0

/-- `r^{-1/2} ≤ √s · (r(s-r))^{-1/2}` on `(0, s)`. -/
private theorem inv_sqrt_le_calib (s r : ℝ) (hr : r ∈ Set.Ioo 0 s) :
    1 / Real.sqrt r ≤ Real.sqrt s * (1 / Real.sqrt (r * (s - r))) := by
  have h1 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr.1).ne'
  have h2 : Real.sqrt (s - r) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)).ne'
  have h3 : Real.sqrt (s - r) ≤ Real.sqrt s := Real.sqrt_le_sqrt (by linarith [hr.1])
  rw [Real.sqrt_mul hr.1.le (s - r)]
  calc 1 / Real.sqrt r
      = Real.sqrt (s - r) * (1 / (Real.sqrt r * Real.sqrt (s - r))) := by
        field_simp
    _ ≤ Real.sqrt s * (1 / (Real.sqrt r * Real.sqrt (s - r))) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)

/-- The bridge Volterra inequality with the beta-fourth-power-compatible rate. -/
theorem bridge_volterra_quantitative_bound (T a b M : ℝ) (g : ℝ → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : Measurable (fun r : Set.Ioc (0 : ℝ) T => g r))
    (hbd : ∀ r ∈ Set.Ioc (0 : ℝ) T, 0 ≤ g r ∧ g r ≤ M)
    (hvol : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      g t ≤ a * Real.sqrt t + b *
        ∫ r in Set.Ioo 0 t, Real.sqrt (t / (r * (t - r))) * g r) :
    ∀ t ∈ Set.Ioc (0 : ℝ) T,
      IntegrableOn (fun r => Real.sqrt (t / (r * (t - r))) * g r)
        (Set.Ioo 0 t) ∧
      IntegrableOn (fun r => g r / Real.sqrt r) (Set.Ioo 0 t) ∧
      g t ≤ a * Real.sqrt t * (1 + 2 * b * Real.sqrt t) *
        Real.exp (Real.pi * b ^ 2 * t) := by
  -- a globally measurable, bounded, nonnegative version of `g`
  obtain ⟨G, hGm, hGeq⟩ :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).exists_measurable_extend hm
      (fun _ => ⟨0⟩)
  have hφm : Measurable ((Set.Ioc (0 : ℝ) T).indicator G) := hGm.indicator measurableSet_Ioc
  have hφg : ∀ r ∈ Set.Ioc (0 : ℝ) T, (Set.Ioc (0 : ℝ) T).indicator G r = g r := by
    intro r hr
    rw [Set.indicator_of_mem hr]
    exact congrFun hGeq ⟨r, hr⟩
  have hφ0 : ∀ r, 0 ≤ (Set.Ioc (0 : ℝ) T).indicator G r := by
    intro r
    by_cases hr : r ∈ Set.Ioc (0 : ℝ) T
    · rw [hφg r hr]
      exact (hbd r hr).1
    · simp only [Set.indicator_of_notMem hr, le_refl]
  have hφM : ∀ r, (Set.Ioc (0 : ℝ) T).indicator G r ≤ max M 0 := by
    intro r
    by_cases hr : r ∈ Set.Ioc (0 : ℝ) T
    · rw [hφg r hr]
      exact (hbd r hr).2.trans (le_max_left _ _)
    · simp only [Set.indicator_of_notMem hr]
      exact le_max_right _ _
  -- `h r = φ r / √r`
  have hhm : Measurable fun r => (Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r :=
    hφm.div measurable_id'.sqrt
  have hh0 : ∀ r, 0 ≤ (Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r :=
    fun r => div_nonneg (hφ0 r) (Real.sqrt_nonneg r)
  -- `h` is integrable on every `(0, s)`
  have hhint : ∀ s, 0 < s →
      IntegrableOn (fun r => (Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r)
        (Set.Ioo 0 s) := by
    intro s hs
    have hk := (GreensCDRP.Analysis.arcsinKernel_integrableOn s hs).const_mul
      (max M 0 * Real.sqrt s)
    refine hk.mono' hhm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 r)]
    calc (Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r
        = (Set.Ioc (0 : ℝ) T).indicator G r * (1 / Real.sqrt r) := by ring
      _ ≤ max M 0 * (Real.sqrt s * (1 / Real.sqrt (r * (s - r)))) :=
          mul_le_mul (hφM r) (inv_sqrt_le_calib s r hr) (by positivity) (le_max_right _ _)
      _ = max M 0 * Real.sqrt s * (1 / Real.sqrt (r * (s - r))) := by ring
  -- the kernel `(s - r)^{-1/2} h(r)` is integrable on `(0, s)`
  have hkhint : ∀ s, 0 < s → IntegrableOn
      (fun r => (1 / Real.sqrt (s - r)) *
        ((Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r)) (Set.Ioo 0 s) := by
    intro s hs
    have hk := (integrableOn_integral_half_kernel s hs).1.const_mul (max M 0)
    have hmeas : Measurable fun r => (1 / Real.sqrt (s - r)) *
        ((Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r) :=
      ((measurable_const.sub measurable_id').sqrt.const_div 1).mul hhm
    refine hk.mono' hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hh0 r))]
    calc (1 / Real.sqrt (s - r)) * ((Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r)
        = (Set.Ioc (0 : ℝ) T).indicator G r *
            ((1 / Real.sqrt (s - r)) * (1 / Real.sqrt r)) := by ring
      _ ≤ max M 0 * ((1 / Real.sqrt (s - r)) * (1 / Real.sqrt r)) :=
          mul_le_mul_of_nonneg_right (hφM r) (by positivity)
  -- step 1: divide the Volterra inequality by `√s`
  have hstep1 : ∀ s ∈ Set.Ioc (0 : ℝ) T,
      (Set.Ioc (0 : ℝ) T).indicator G s / Real.sqrt s ≤ a + b *
        ∫ r in Set.Ioo 0 s, (1 / Real.sqrt (s - r)) *
          ((Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r) := by
    intro s hs
    have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs.1
    have heq : ∫ r in Set.Ioo 0 s, Real.sqrt (s / (r * (s - r))) * g r =
        Real.sqrt s * ∫ r in Set.Ioo 0 s, (1 / Real.sqrt (s - r)) *
          ((Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hrT : r ∈ Set.Ioc (0 : ℝ) T := ⟨hr.1, hr.2.le.trans hs.2⟩
      have hr1 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr.1).ne'
      have hr2 : Real.sqrt (s - r) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)).ne'
      rw [hφg r hrT, Real.sqrt_div hs.1.le, Real.sqrt_mul hr.1.le]
      field_simp
    have h1 := hvol s hs
    rw [heq] at h1
    rw [hφg s hs, div_le_iff₀ hsq]
    calc g s ≤ a * Real.sqrt s + b * (Real.sqrt s * ∫ r in Set.Ioo 0 s,
          (1 / Real.sqrt (s - r)) * ((Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r)) := h1
      _ = (a + b * ∫ r in Set.Ioo 0 s, (1 / Real.sqrt (s - r)) *
          ((Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r)) * Real.sqrt s := by ring
  -- step 2: substitute once and use the half-convolution square (Fubini)
  have hstep2 : ∀ s ∈ Set.Ioc (0 : ℝ) T,
      (∫ r in Set.Ioo 0 s, (1 / Real.sqrt (s - r)) *
          ((Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r)) ≤
        2 * a * Real.sqrt s + b * Real.pi *
          ∫ r in Set.Ioo 0 s, (Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r := by
    intro s hs
    have hF0 : ∀ r u : ℝ, 0 ≤ (if u < r then
        (1 / Real.sqrt (s - r)) * ((1 / Real.sqrt (r - u)) *
          ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) else 0) := by
      intro r u
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hh0 u))
      · exact le_rfl
    have hFm : Measurable fun p : ℝ × ℝ => if p.2 < p.1 then
        (1 / Real.sqrt (s - p.1)) * ((1 / Real.sqrt (p.1 - p.2)) *
          ((Set.Ioc (0 : ℝ) T).indicator G p.2 / Real.sqrt p.2)) else 0 := by
      refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
      exact ((measurable_const.sub measurable_fst).sqrt.const_div 1).mul
        (((measurable_fst.sub measurable_snd).sqrt.const_div 1).mul (hhm.comp measurable_snd))
    have hinner_u : ∀ u ∈ Set.Ioo 0 s,
        IntegrableOn (fun r => if u < r then
          (1 / Real.sqrt (s - r)) * ((1 / Real.sqrt (r - u)) *
            ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) else 0) (Set.Ioo 0 s) ∧
        ∫ r in Set.Ioo 0 s, (if u < r then
          (1 / Real.sqrt (s - r)) * ((1 / Real.sqrt (r - u)) *
            ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) else 0) =
          Real.pi * ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u) := by
      intro u hu
      obtain ⟨hki, hkv⟩ := shifted_half_kernel_calib u s hu.2
      have hind : (fun r => if u < r then
          (1 / Real.sqrt (s - r)) * ((1 / Real.sqrt (r - u)) *
            ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) else 0) =
          (Set.Ioi u).indicator (fun r =>
            ((1 / Real.sqrt (s - r)) * (1 / Real.sqrt (r - u))) *
              ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) := by
        funext r
        split_ifs with hr
        · rw [Set.indicator_of_mem (show r ∈ Set.Ioi u from hr), mul_assoc]
        · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi u from hr)]
      have hset : Set.Ioi u ∩ Set.Ioo 0 s = Set.Ioo u s := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        constructor
        · rintro ⟨h1, -, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨h1, hu.1.trans h1, h3⟩
      rw [hind]
      constructor
      · rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioi, hset]
        exact hki.mul_const _
      · rw [setIntegral_indicator measurableSet_Ioi, Set.inter_comm, hset, integral_mul_const,
          hkv]
    have hFint : Integrable (Function.uncurry fun r u : ℝ => if u < r then
        (1 / Real.sqrt (s - r)) * ((1 / Real.sqrt (r - u)) *
          ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) else 0)
        ((volume.restrict (Set.Ioo 0 s)).prod (volume.restrict (Set.Ioo 0 s))) := by
      refine (integrable_prod_iff' hFm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact (hinner_u u hu).1
      · refine ((hhint s hs.1).const_mul Real.pi).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [← (hinner_u u hu).2]
        refine integral_congr_ae ?_
        filter_upwards with r
        exact (Real.norm_of_nonneg (hF0 r u)).symm
    have hswap := integral_integral_swap hFint
    have hinner_r : ∀ r ∈ Set.Ioo 0 s,
        ∫ u in Set.Ioo 0 s, (if u < r then
          (1 / Real.sqrt (s - r)) * ((1 / Real.sqrt (r - u)) *
            ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) else 0) =
        (1 / Real.sqrt (s - r)) * ∫ u in Set.Ioo 0 r, (1 / Real.sqrt (r - u)) *
          ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u) := by
      intro r hr
      have hind : (fun u => if u < r then
          (1 / Real.sqrt (s - r)) * ((1 / Real.sqrt (r - u)) *
            ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) else 0) =
          (Set.Iio r).indicator (fun u => (1 / Real.sqrt (s - r)) *
            ((1 / Real.sqrt (r - u)) *
              ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u))) := by
        funext u
        split_ifs with hu
        · rw [Set.indicator_of_mem (show u ∈ Set.Iio r from hu)]
        · rw [Set.indicator_of_notMem (show u ∉ Set.Iio r from hu)]
      have hset : Set.Ioo 0 s ∩ Set.Iio r = Set.Ioo 0 r := by
        rw [Set.Ioo_inter_Iio, min_eq_right hr.2.le]
      rw [hind, setIntegral_indicator measurableSet_Iio, hset, integral_const_mul]
    have houter : IntegrableOn (fun r => (1 / Real.sqrt (s - r)) *
        ∫ u in Set.Ioo 0 r, (1 / Real.sqrt (r - u)) *
          ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) (Set.Ioo 0 s) := by
      refine hFint.integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hinner_r r hr
    have hfub : ∫ r in Set.Ioo 0 s, (1 / Real.sqrt (s - r)) *
        ∫ u in Set.Ioo 0 r, (1 / Real.sqrt (r - u)) *
          ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u) =
        Real.pi * ∫ u in Set.Ioo 0 s, (Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u := by
      rw [← setIntegral_congr_fun measurableSet_Ioo hinner_r, hswap, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu => (hinner_u u hu).2
    obtain ⟨hk1, hk2⟩ := kernel_sub_integral_calib s hs.1
    have hmono : ∫ r in Set.Ioo 0 s, (1 / Real.sqrt (s - r)) *
          ((Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r) ≤
        ∫ r in Set.Ioo 0 s, (a * (1 / Real.sqrt (s - r)) + b * ((1 / Real.sqrt (s - r)) *
          ∫ u in Set.Ioo 0 r, (1 / Real.sqrt (r - u)) *
            ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u))) := by
      refine setIntegral_mono_on (hkhint s hs.1) ((hk1.const_mul a).add (houter.const_mul b))
        measurableSet_Ioo fun r hr => ?_
      have hrT : r ∈ Set.Ioc (0 : ℝ) T := ⟨hr.1, hr.2.le.trans hs.2⟩
      have hk0 : 0 ≤ 1 / Real.sqrt (s - r) := by positivity
      calc (1 / Real.sqrt (s - r)) * ((Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r)
          ≤ (1 / Real.sqrt (s - r)) * (a + b * ∫ u in Set.Ioo 0 r, (1 / Real.sqrt (r - u)) *
              ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) :=
            mul_le_mul_of_nonneg_left (hstep1 r hrT) hk0
        _ = a * (1 / Real.sqrt (s - r)) + b * ((1 / Real.sqrt (s - r)) *
              ∫ u in Set.Ioo 0 r, (1 / Real.sqrt (r - u)) *
                ((Set.Ioc (0 : ℝ) T).indicator G u / Real.sqrt u)) := by ring
    rw [integral_add (hk1.const_mul a) (houter.const_mul b), integral_const_mul,
      integral_const_mul, hk2, hfub] at hmono
    linarith
  -- step 3: the integrability conjuncts, then the ordinary inequality and Gronwall
  intro t ht
  have hrt : ∀ r ∈ Set.Ioo 0 t, r ∈ Set.Ioc (0 : ℝ) T :=
    fun r hr => ⟨hr.1, hr.2.le.trans ht.2⟩
  refine ⟨?_, ?_, ?_⟩
  · have hk := (GreensCDRP.Analysis.arcsinKernel_integrableOn t ht.1).const_mul
      (Real.sqrt t * max M 0)
    have hmeas : AEStronglyMeasurable (fun r => Real.sqrt (t / (r * (t - r))) * g r)
        (volume.restrict (Set.Ioo 0 t)) := by
      have hm1 : Measurable fun r : ℝ =>
          Real.sqrt (t / (r * (t - r))) * (Set.Ioc (0 : ℝ) T).indicator G r :=
        (measurable_const.div (measurable_id'.mul
          (measurable_const.sub measurable_id'))).sqrt.mul hφm
      refine hm1.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [hφg r (hrt r hr)]
    refine hk.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hgr := hbd r (hrt r hr)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hgr.1),
      Real.sqrt_div ht.1.le]
    calc Real.sqrt t / Real.sqrt (r * (t - r)) * g r
        ≤ Real.sqrt t / Real.sqrt (r * (t - r)) * max M 0 :=
          mul_le_mul_of_nonneg_left (hgr.2.trans (le_max_left _ _)) (by positivity)
      _ = Real.sqrt t * max M 0 * (1 / Real.sqrt (r * (t - r))) := by ring
  · exact (hhint t ht.1).congr_fun (fun r hr => by dsimp only; rw [hφg r (hrt r hr)])
      measurableSet_Ioo
  · have hb' : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        (Set.Ioc (0 : ℝ) T).indicator G s / Real.sqrt s ≤
          a * (1 + 2 * b * Real.sqrt t) + Real.pi * b ^ 2 *
            ∫ r in Set.Ioo 0 s, (Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r := by
      intro s hs
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 := hstep1 s hsT
      have h6 := mul_le_mul_of_nonneg_left (hstep2 s hsT) hb
      have h5 : a * b * Real.sqrt s ≤ a * b * Real.sqrt t :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) (mul_nonneg ha hb)
      linarith
    have hgron : (Set.Ioc (0 : ℝ) T).indicator G t / Real.sqrt t ≤
        a * (1 + 2 * b * Real.sqrt t) * Real.exp (Real.pi * b ^ 2 * t) :=
      integral_gronwall_le_of_integrable t (a * (1 + 2 * b * Real.sqrt t)) (Real.pi * b ^ 2)
        (fun r => (Set.Ioc (0 : ℝ) T).indicator G r / Real.sqrt r) (by positivity)
        (hhint t ht.1) hb' t ⟨ht.1, le_rfl⟩
    have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
    rw [hφg t ht, div_le_iff₀ hsq] at hgron
    calc g t ≤ a * (1 + 2 * b * Real.sqrt t) * Real.exp (Real.pi * b ^ 2 * t) *
          Real.sqrt t := hgron
      _ = a * Real.sqrt t * (1 + 2 * b * Real.sqrt t) *
          Real.exp (Real.pi * b ^ 2 * t) := by ring

end GreensCDRP

end
