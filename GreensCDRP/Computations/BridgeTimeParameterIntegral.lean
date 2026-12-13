module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GreensCDRP.Analysis.ArcsinIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The guarded parameter integral and elementary integrals in `lem:withgap`. -/

@[expose] public section

namespace GreensCDRP.BridgeTimeParameterIntegral

open MeasureTheory Set Filter
open scoped Topology

private lemma arcsin_sqrt_deriv (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (hrs : r < s) :
    HasDerivAt (fun u : ℝ => Real.arcsin (Real.sqrt (u / s)))
      (1 / (2 * Real.sqrt (r * (s - r)))) r := by
  have hq : 0 < r / s := div_pos hr hs
  have hq1 : r / s < 1 := (div_lt_one hs).mpr hrs
  have hroot : 0 < Real.sqrt (r / s) := Real.sqrt_pos.mpr hq
  have hroot1 : Real.sqrt (r / s) < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hq.le hq1
  have hd := (Real.hasDerivAt_arcsin (by linarith : Real.sqrt (r / s) ≠ -1)
    (ne_of_lt hroot1)).comp r (((hasDerivAt_id r).div_const s).sqrt (ne_of_gt hq))
  have heq : Real.sqrt (1 - Real.sqrt (r / s) ^ 2) * Real.sqrt (r / s) =
      Real.sqrt (r * (s - r)) / s := by
    rw [Real.sq_sqrt hq.le, ← Real.sqrt_mul (by linarith : 0 ≤ 1 - r / s)]
    have hpoly : (1 - r / s) * (r / s) = r * (s - r) / s ^ 2 := by field_simp
    rw [hpoly, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  convert hd using 1
  · rfl
  · simp only [id_eq]
    have hn : Real.sqrt (r * (s - r)) ≠ 0 := by positivity
    have hn' : Real.sqrt (1 - Real.sqrt (r / s) ^ 2) ≠ 0 := by
      rw [Real.sq_sqrt hq.le]; positivity
    field_simp [ne_of_gt hs, ne_of_gt hroot, hn, hn']
    nlinarith only [(eq_div_iff (ne_of_gt hs)).mp heq]

/-- The two elementary integrals used after differentiating `J` in `lem:withgap`. -/
theorem elementary_integrals (t h : ℝ) (ht : 0 < t) (hh : 0 < h) :
    IntegrableOn (fun r : ℝ => Real.sqrt r / ((t + h - r) * Real.sqrt (t + h - r))) (Ioo 0 t) ∧
    IntegrableOn (fun r : ℝ => Real.sqrt (r / (t + h - r))) (Ioo 0 t) ∧
    (∫ r in Ioo 0 t, Real.sqrt r / ((t + h - r) * Real.sqrt (t + h - r))) =
      2 * Real.sqrt (t / h) - 2 * Real.arcsin (Real.sqrt (t / (t + h))) ∧
    (∫ r in Ioo 0 t, Real.sqrt (r / (t + h - r))) =
      -Real.sqrt (h * t) + (t + h) * Real.arcsin (Real.sqrt (t / (t + h))) := by
  let s := t + h
  have hs : 0 < s := by dsimp [s]; positivity
  have hts : t < s := by dsimp [s]; linarith
  -- Differentiate the two primitives displayed in the proof of lem:withgap.
  let A : ℝ → ℝ := fun r => Real.arcsin (Real.sqrt (r / s))
  let P : ℝ → ℝ := fun r => 2 * (Real.sqrt r / Real.sqrt (s - r) - A r)
  let Q : ℝ → ℝ := fun r => -Real.sqrt (r * (s - r)) + s * A r
  have hcP : ContinuousOn P (Icc 0 t) := by
    intro r hr
    have hsr : 0 < s - r := by linarith only [hr.2, hts]
    dsimp [P, A]
    fun_prop (disch := positivity)
  have hcQ : ContinuousOn Q (Icc 0 t) := by dsimp [Q, A]; fun_prop
  have hd : ∀ r ∈ Ioo 0 t,
      HasDerivAt P (Real.sqrt r / ((s - r) * Real.sqrt (s - r))) r ∧
      HasDerivAt Q (Real.sqrt (r / (s - r))) r := by
    intro r hr
    have hr0 := hr.1
    have hsr : 0 < s - r := by linarith only [hr.2, hts]
    have hrr : Real.sqrt (r * (s - r)) = Real.sqrt r * Real.sqrt (s - r) :=
      Real.sqrt_mul hr0.le _
    have ha := arcsin_sqrt_deriv s r hs hr0 (hr.2.trans hts)
    have hb := (((hasDerivAt_id r).sqrt (ne_of_gt hr0)).div
      (((hasDerivAt_const r s).sub (hasDerivAt_id r)).sqrt (ne_of_gt hsr))
      (by positivity : Real.sqrt (s - r) ≠ 0)).sub ha
    have hm : HasDerivAt (fun u : ℝ => u * (s - u)) (s - 2 * r) r := by
      convert (hasDerivAt_id r).mul ((hasDerivAt_const r s).sub (hasDerivAt_id r)) using 1
      · rfl
      · dsimp; ring
    have hq := (hm.sqrt (ne_of_gt (mul_pos hr0 hsr))).neg.add (ha.const_mul s)
    constructor
    · convert hb.const_mul 2 using 1 <;> dsimp [P, A]
      rw [hrr]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hr0), ne_of_gt (Real.sqrt_pos.mpr hsr)]
      nlinarith only [Real.sq_sqrt hr0.le, Real.sq_sqrt hsr.le]
    · convert hq using 1
      rw [Real.sqrt_div hr0.le, hrr]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hr0), ne_of_gt (Real.sqrt_pos.mpr hsr)]
      nlinarith only [Real.sq_sqrt hr0.le, Real.sq_sqrt hsr.le]
  -- Their nonnegative derivatives are integrable; FTC evaluates both integrals.
  have hiPoc := intervalIntegral.integrableOn_deriv_of_nonneg hcP
    (fun r hr => (hd r hr).1) (fun r hr => div_nonneg (Real.sqrt_nonneg r)
      (mul_nonneg (by linarith only [hr.2, hts]) (Real.sqrt_nonneg _)))
  have hiQoc := intervalIntegral.integrableOn_deriv_of_nonneg hcQ
    (fun r hr => (hd r hr).2) (fun _ _ => Real.sqrt_nonneg _)
  have hiP : IntervalIntegrable (fun r : ℝ => Real.sqrt r / ((s - r) * Real.sqrt (s - r))) volume 0 t := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  have hiQ : IntervalIntegrable (fun r : ℝ => Real.sqrt (r / (s - r))) volume 0 t := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  refine ⟨(integrableOn_Ioc_iff_integrableOn_Ioo).mp hiPoc,
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp hiQoc, ?_, ?_⟩
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hcP (fun r hr => (hd r hr).1) hiP]
    dsimp [P, A, s]
    simp only [zero_div, Real.sqrt_zero, Real.arcsin_zero, sub_zero]
    rw [show t + h - t = h by ring]
    simp only [Real.sqrt_div ht.le]
    ring
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hcQ (fun r hr => (hd r hr).2) hiQ]
    dsimp [Q, A, s]
    simp only [zero_div, Real.sqrt_zero, Real.arcsin_zero, zero_mul, neg_zero, mul_zero, add_zero, sub_zero]
    rw [show t + h - t = h by ring, mul_comm t h]

private lemma integrand_le (t a u H r : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (huH : u ≤ H) (hr : r ∈ Ioo 0 t) :
    Real.sqrt (t + u) / Real.sqrt (r * (t + u - r)) * Real.exp (-a * u * r) ≤
      Real.sqrt (t + H) * (1 / Real.sqrt (r * (t - r))) := by
  have hr0 := hr.1
  have htr : 0 < t - r := sub_pos.mpr hr.2
  have htur : 0 < t + u - r := by linarith only [htr, hu]
  calc
    _ ≤ Real.sqrt (t + u) / Real.sqrt (r * (t + u - r)) := by
      apply mul_le_of_le_one_right (by positivity)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hu) hr0.le)
    _ ≤ Real.sqrt (t + H) / Real.sqrt (r * (t - r)) := by gcongr; linarith only [hu, huH]
    _ = _ := by ring

/-- Integrability of the parameter integrand in `lem:withgap`, including `h = 0`. -/
theorem integrableOn_integrand (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a)
    (h : ℝ) (hh : 0 ≤ h) :
    IntegrableOn (fun r : ℝ => Real.sqrt (t + h) / Real.sqrt (r * (t + h - r)) *
      Real.exp (-a * h * r)) (Ioo 0 t) := by
  apply ((Analysis.arcsinKernel_integrableOn t ht).const_mul (Real.sqrt (t + h))).mono'
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact integrand_le t a h h r ha hh le_rfl hr

/-- The guarded integral `J(h)` of `lem:withgap`, with `a = x²/(2δ³)`. -/
noncomputable def J (t : ℝ) (_ht : 0 < t) (a : ℝ) (_ha : 0 ≤ a)
    (h : ℝ) (_hh : 0 ≤ h) : ℝ :=
  1 / (2 * Real.sqrt Real.pi) * ∫ r in Ioo 0 t,
    Real.sqrt (t + h) / Real.sqrt (r * (t + h - r)) * Real.exp (-a * h * r)

/-- Domination by the arcsine kernel gives continuity at zero in `lem:withgap`. -/
theorem continuousOn_integral (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a)
    (H : ℝ) (_hH : 0 ≤ H) :
    ContinuousOn (fun h : ℝ => 1 / (2 * Real.sqrt Real.pi) * ∫ r in Ioo 0 t,
      Real.sqrt (t + h) / Real.sqrt (r * (t + h - r)) * Real.exp (-a * h * r)) (Icc 0 H) := by
  apply ContinuousOn.const_mul _ _
  apply continuousOn_of_dominated (μ := volume.restrict (Ioo 0 t))
    (bound := fun r : ℝ => Real.sqrt (t + H) * (1 / Real.sqrt (r * (t - r))))
  · intro h hh
    exact (integrableOn_integrand t ht a ha h hh.1).aestronglyMeasurable
  · intro h hh
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact integrand_le t a h H r ha hh.1 hh.2 hr
  · exact (Analysis.arcsinKernel_integrableOn t ht).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    intro h hh
    have hr0 := hr.1
    have htr : 0 < t - r := sub_pos.mpr hr.2
    have htur : 0 < t + h - r := by linarith only [htr, hh.1]
    fun_prop (disch := positivity)

/-- The value `J(0) = I(0)` in `lem:withgap`. -/
theorem J_zero (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) :
    J t ht a ha 0 (le_refl 0) = Real.sqrt (Real.pi * t) / 2 := by
  unfold J
  simp only [add_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
  have heq : (fun r : ℝ => Real.sqrt t / Real.sqrt (r * (t - r))) =
      (fun r : ℝ => Real.sqrt t * (1 / Real.sqrt (r * (t - r)))) := by funext r; ring
  rw [heq]
  rw [integral_const_mul, Analysis.integral_arcsinKernel t ht, Real.sqrt_mul Real.pi_nonneg]
  have hp := Real.sq_sqrt Real.pi_nonneg
  field_simp
  nlinarith only [hp]

private lemma integrand_deriv (t a u r : ℝ) (hu : 0 < u) (hr : r ∈ Ioo 0 t) :
    HasDerivAt (fun h : ℝ => Real.sqrt (t + h) / Real.sqrt (r * (t + h - r)) * Real.exp (-a * h * r))
      (- (r / (2 * (t + u) * (t + u - r)) + a * r) *
        (Real.sqrt (t + u) / Real.sqrt (r * (t + u - r)) * Real.exp (-a * u * r))) u := by
  have hr0 := hr.1
  have ht : 0 < t := hr.1.trans hr.2
  have hs : 0 < t + u := by positivity
  have hsr : 0 < t + u - r := by linarith only [hu, hr.2]
  have hd := ((((hasDerivAt_const u t).add (hasDerivAt_id u)).sqrt (ne_of_gt hs)).div
    ((((hasDerivAt_const u t).add (hasDerivAt_id u)).sub_const r).const_mul r |>.sqrt
      (ne_of_gt (mul_pos hr0 hsr))) (by positivity : Real.sqrt (r * (t + u - r)) ≠ 0)).mul
    (((((hasDerivAt_id u).const_mul (-a)).mul_const r)).exp)
  convert hd using 1 <;> dsimp
  · ext h
    rfl
  · simp only [zero_add, mul_one]
    have hp := Real.sq_sqrt hs.le
    have hq := Real.sq_sqrt (mul_pos hr0 hsr).le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hs),
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hr0 hsr)), ne_of_gt hs, ne_of_gt hsr]
    rw [hp, hq]
    ring

/-- Differentiation under `J` in `lem:withgap`, with an integrable derivative. -/
theorem hasDerivAt_integral (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a)
    (h : ℝ) (hh : 0 < h) :
    IntegrableOn (fun r : ℝ => -(r / (2 * (t + h) * (t + h - r)) + a * r) *
      (Real.sqrt (t + h) / Real.sqrt (r * (t + h - r)) * Real.exp (-a * h * r))) (Ioo 0 t) ∧
    HasDerivAt (fun u : ℝ => 1 / (2 * Real.sqrt Real.pi) * ∫ r in Ioo 0 t,
      Real.sqrt (t + u) / Real.sqrt (r * (t + u - r)) * Real.exp (-a * u * r))
      (1 / (2 * Real.sqrt Real.pi) * ∫ r in Ioo 0 t,
        -(r / (2 * (t + h) * (t + h - r)) + a * r) *
          (Real.sqrt (t + h) / Real.sqrt (r * (t + h - r)) * Real.exp (-a * h * r))) h := by
  -- On a neighborhood of positive h, dominate derivatives by a fixed arcsine kernel.
  let F : ℝ → ℝ → ℝ := fun u r => Real.sqrt (t + u) / Real.sqrt (r * (t + u - r)) * Real.exp (-a * u * r)
  let D : ℝ → ℝ → ℝ := fun u r => -(r / (2 * (t + u) * (t + u - r)) + a * r) * F u r
  let C := (1 / h + a * t) * Real.sqrt (t + h + 1)
  have hmeas : ∀ u : ℝ, AEStronglyMeasurable (F u) (volume.restrict (Ioo 0 t)) := by
    intro u
    apply Measurable.aestronglyMeasurable
    dsimp [F]; fun_prop
  have hdm : AEStronglyMeasurable (D h) (volume.restrict (Ioo 0 t)) := by
    apply Measurable.aestronglyMeasurable
    dsimp [D, F]; fun_prop
  have hb : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) t)), ∀ u ∈ Ioo (h / 2) (h + 1),
      ‖D u r‖ ≤ C * (1 / Real.sqrt (r * (t - r))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    intro u hu
    have hu0 : 0 < u := by linarith only [hu.1, hh]
    have hr0 := hr.1
    have hs : 0 < t + u := by positivity
    have hsr : 0 < t + u - r := by linarith only [hr.2, hu0]
    have hcoef : r / (2 * (t + u) * (t + u - r)) ≤ 1 / h := by
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * (t + u) * (t + u - r)) hh).mpr
      have huH : h ≤ 2 * (t + u - r) := by linarith only [hr.2, hu.1]
      nlinarith only [mul_le_mul_of_nonneg_left huH hs.le,
        mul_nonneg (by linarith : 0 ≤ t + u - r) hh.le]
    have hc : r / (2 * (t + u) * (t + u - r)) + a * r ≤ 1 / h + a * t := by
      nlinarith only [hcoef, mul_le_mul_of_nonneg_left hr.2.le ha]
    dsimp [D]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (by dsimp [F]; positivity)]
    calc
      _ ≤ (1 / h + a * t) * (Real.sqrt (t + (h + 1)) * (1 / Real.sqrt (r * (t - r)))) :=
        mul_le_mul hc (integrand_le t a u (h + 1) r ha hu0.le hu.2.le hr)
          (by positivity) (by positivity)
      _ = _ := by dsimp [C]; rw [add_assoc]; ring
  have hdiff : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) t)), ∀ u ∈ Ioo (h / 2) (h + 1),
      HasDerivAt (fun u => F u r) (D u r) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    intro u hu
    exact integrand_deriv t a u r (by linarith only [hu.1, hh]) hr
  -- Differentiate under the integral using that common integrable majorant.
  obtain ⟨hi, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : h / 2 < h) (by linarith : h < h + 1))
    (Eventually.of_forall hmeas) (integrableOn_integrand t ht a ha h hh.le) hdm hb
    ((Analysis.arcsinKernel_integrableOn t ht).const_mul C) hdiff
  exact ⟨hi, hd.const_mul _⟩

/-- The lower bound on `J'` in `lem:withgap`, using its two elementary integrals. -/
theorem derivative_lower_bound (δ t a h T : ℝ) (hδ : 0 < δ) (hδt : δ ≤ t)
    (ha : 0 ≤ a) (hh : 0 < h) (hT : t + h ≤ T) :
    -(T / (2 * δ * Real.sqrt Real.pi) / Real.sqrt h +
      a * Real.sqrt Real.pi * T ^ (3 / 2 : ℝ) / 4) ≤
      1 / (2 * Real.sqrt Real.pi) * ∫ r in Ioo 0 t,
        -(r / (2 * (t + h) * (t + h - r)) + a * r) *
          (Real.sqrt (t + h) / Real.sqrt (r * (t + h - r)) * Real.exp (-a * h * r)) := by
  have ht := hδ.trans_le hδt
  have hs : 0 < t + h := by positivity
  have hTpos := hs.trans_le hT
  obtain ⟨hP, hQ, hPeq, hQeq⟩ := elementary_integrals t h ht hh
  let P : ℝ → ℝ := fun r => Real.sqrt r / ((t + h - r) * Real.sqrt (t + h - r))
  let Q : ℝ → ℝ := fun r => Real.sqrt (r / (t + h - r))
  have hi := (hasDerivAt_integral t ht a ha h hh).1
  -- Remove the exponential and bound the two positive derivative terms.
  have hpoint : ∀ r ∈ Ioo 0 t,
      -(Real.sqrt T * (1 / (2 * δ) * P r + a * Q r)) ≤
        -(r / (2 * (t + h) * (t + h - r)) + a * r) *
          (Real.sqrt (t + h) / Real.sqrt (r * (t + h - r)) * Real.exp (-a * h * r)) := by
    intro r hr
    have hr0 := hr.1
    have hsr : 0 < t + h - r := by linarith only [hr.2, hh]
    have heq : (r / (2 * (t + h) * (t + h - r)) + a * r) *
        (Real.sqrt (t + h) / Real.sqrt (r * (t + h - r))) =
        Real.sqrt (t + h) * (1 / (2 * (t + h)) * P r + a * Q r) := by
      dsimp [P, Q]
      rw [Real.sqrt_mul hr0.le, Real.sqrt_div hr0.le]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hr0),
        ne_of_gt (Real.sqrt_pos.mpr hsr), ne_of_gt hs, ne_of_gt hsr]
      nlinarith only [Real.sq_sqrt hr0.le]
    have hP0 : 0 ≤ P r := by dsimp [P]; positivity
    have hQ0 : 0 ≤ Q r := Real.sqrt_nonneg _
    have hcoef : 1 / (2 * (t + h)) ≤ 1 / (2 * δ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hδt, hh])
    have he : Real.exp (-a * h * r) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hh.le) hr0.le)
    have hb : (Real.sqrt (t + h) * (1 / (2 * (t + h)) * P r + a * Q r)) * Real.exp (-a * h * r) ≤
        Real.sqrt T * (1 / (2 * δ) * P r + a * Q r) := by
      calc
        _ ≤ Real.sqrt (t + h) * (1 / (2 * (t + h)) * P r + a * Q r) :=
          mul_le_of_le_one_right (by positivity) he
        _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hT)
          (add_le_add (mul_le_mul_of_nonneg_right hcoef hP0) (le_refl _))
          (by positivity) (Real.sqrt_nonneg _)
    rw [← heq] at hb
    convert neg_le_neg hb using 1; ring
  have hint : -(Real.sqrt T * (1 / (2 * δ) * (∫ r in Ioo 0 t, P r) + a * (∫ r in Ioo 0 t, Q r))) ≤
      ∫ r in Ioo 0 t, -(r / (2 * (t + h) * (t + h - r)) + a * r) *
        (Real.sqrt (t + h) / Real.sqrt (r * (t + h - r)) * Real.exp (-a * h * r)) := by
    have h := integral_mono_ae (((hP.const_mul (1 / (2 * δ))).add (hQ.const_mul a)).const_mul
      (Real.sqrt T) |>.neg) hi
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; exact hpoint r hr)
    change (∫ r in Ioo 0 t, -(Real.sqrt T * (1 / (2 * δ) * P r + a * Q r))) ≤ _ at h
    rw [integral_neg, integral_const_mul, integral_add
      (hP.const_mul (1 / (2 * δ))) (hQ.const_mul a), integral_const_mul, integral_const_mul] at h
    exact h
  -- The elementary evaluations give the source bounds after discarding nonnegative terms.
  have hPle : (∫ r in Ioo 0 t, P r) ≤ 2 * Real.sqrt (t / h) := by
    dsimp [P]
    rw [hPeq]
    have hnonneg := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg (t / (t + h)))
    linarith only [hnonneg]
  have hQle : (∫ r in Ioo 0 t, Q r) ≤ Real.pi * T / 2 := by
    dsimp [Q]
    rw [hQeq]
    have harc := Real.arcsin_le_pi_div_two (Real.sqrt (t / (t + h)))
    have hm := mul_le_mul_of_nonneg_left harc hs.le
    have hT' := mul_le_mul_of_nonneg_left hT Real.pi_nonneg
    have hroot := Real.sqrt_nonneg (h * t)
    nlinarith only [hm, hT', hroot]
  have hfirst : Real.sqrt T * (1 / (2 * δ) * (2 * Real.sqrt (t / h))) ≤ T / (δ * Real.sqrt h) := by
    rw [Real.sqrt_div ht.le]
    have hprod : Real.sqrt T * Real.sqrt t ≤ T := by
      calc
        _ ≤ Real.sqrt T * Real.sqrt T :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hT, hh] : t ≤ T))
            (Real.sqrt_nonneg T)
        _ = T := Real.mul_self_sqrt hTpos.le
    have heq : Real.sqrt T * (1 / (2 * δ) * (2 * (Real.sqrt t / Real.sqrt h))) =
        (Real.sqrt T * Real.sqrt t) / (δ * Real.sqrt h) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right hprod (by positivity)
  have hpower : T ^ (3 / 2 : ℝ) = T * Real.sqrt T := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hTpos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have htotal : Real.sqrt T * (1 / (2 * δ) * (∫ r in Ioo 0 t, P r) + a * (∫ r in Ioo 0 t, Q r)) ≤
      T / (δ * Real.sqrt h) + a * Real.pi * T ^ (3 / 2 : ℝ) / 2 := by
    calc
      _ ≤ Real.sqrt T * (1 / (2 * δ) * (2 * Real.sqrt (t / h)) + a * (Real.pi * T / 2)) := by
        gcongr
      _ = Real.sqrt T * (1 / (2 * δ) * (2 * Real.sqrt (t / h))) + a * Real.pi * T ^ (3 / 2 : ℝ) / 2 := by
        rw [hpower]; ring
      _ ≤ _ := add_le_add hfirst (le_refl _)
  have hm := mul_le_mul_of_nonneg_left ((neg_le_neg htotal).trans hint)
    (show 0 ≤ 1 / (2 * Real.sqrt Real.pi) by positivity)
  have hcoef : 1 / (2 * Real.sqrt Real.pi) *
      -(T / (δ * Real.sqrt h) + a * Real.pi * T ^ (3 / 2 : ℝ) / 2) =
      -(T / (2 * δ * Real.sqrt Real.pi) / Real.sqrt h + a * Real.sqrt Real.pi * T ^ (3 / 2 : ℝ) / 4) := by
    have hp := Real.sq_sqrt Real.pi_nonneg
    field_simp
    rw [hp]
    ring
  rwa [hcoef] at hm

/-- Integrating the derivative lower bound from zero in `lem:withgap`. -/
theorem lower_bound (δ t a h T : ℝ) (hδ : 0 < δ) (hδt : δ ≤ t) (ha : 0 ≤ a)
    (hh : 0 ≤ h) (hT : t + h ≤ T) :
    Real.sqrt (Real.pi * t) / 2 - T / (δ * Real.sqrt Real.pi) * Real.sqrt h -
      h * (a * Real.sqrt Real.pi * T ^ (3 / 2 : ℝ) / 4) ≤ J t (hδ.trans_le hδt) a ha h hh := by
  -- Add the explicit error primitive; its derivative is nonnegative on (0,h).
  have ht := hδ.trans_le hδt
  let b := a * Real.sqrt Real.pi * T ^ (3 / 2 : ℝ) / 4
  let c := T / (δ * Real.sqrt Real.pi)
  let f : ℝ → ℝ := fun u => (1 / (2 * Real.sqrt Real.pi) * ∫ r in Ioo 0 t,
    Real.sqrt (t + u) / Real.sqrt (r * (t + u - r)) * Real.exp (-a * u * r)) + c * Real.sqrt u + b * u
  have hc : ContinuousOn f (Icc 0 h) :=
    ((continuousOn_integral t ht a ha h hh).add
      (Real.continuous_sqrt.continuousOn.const_mul c)).add (continuousOn_id.const_mul b)
  have hd : ∀ u ∈ interior (Icc 0 h),
      HasDerivWithinAt f
        ((1 / (2 * Real.sqrt Real.pi) * ∫ r in Ioo 0 t,
          -(r / (2 * (t + u) * (t + u - r)) + a * r) *
            (Real.sqrt (t + u) / Real.sqrt (r * (t + u - r)) * Real.exp (-a * u * r))) +
          c * (1 / (2 * Real.sqrt u)) + b) (interior (Icc 0 h)) u := by
    intro u hu
    have hu0 : 0 < u := (show u ∈ Ioo (0 : ℝ) h by simpa only [interior_Icc] using hu).1
    convert (((hasDerivAt_integral t ht a ha u hu0).2.add
      ((Real.hasDerivAt_sqrt (ne_of_gt hu0)).const_mul c)).add
        ((hasDerivAt_id u).const_mul b)).hasDerivWithinAt using 1
    · ext v; rfl
    · simp only [mul_one]
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) h) hc hd
    (fun u hu => by
      have hu' : u ∈ Ioo (0 : ℝ) h := by simpa only [interior_Icc] using hu
      have hb := derivative_lower_bound δ t a u T hδ hδt ha hu'.1 (by linarith only [hu'.2, hT])
      dsimp [b, c]
      convert (by linarith only [hb] : (1 / (2 * Real.sqrt Real.pi) * ∫ r in Ioo 0 t,
        -(r / (2 * (t + u) * (t + u - r)) + a * r) *
          (Real.sqrt (t + u) / Real.sqrt (r * (t + u - r)) * Real.exp (-a * u * r))) +
          T / (2 * δ * Real.sqrt Real.pi) / Real.sqrt u + a * Real.sqrt Real.pi * T ^ (3 / 2 : ℝ) / 4 ≥ 0) using 1
      ring)
  -- Domination supplies continuity at zero, so monotonicity integrates the estimate.
  have h := hm ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  change J t ht a ha 0 (le_refl 0) + c * Real.sqrt 0 + b * 0 ≤ J t ht a ha _ hh + c * Real.sqrt _ + b * _ at h
  rw [J_zero t ht a ha] at h
  simp only [Real.sqrt_zero, mul_zero, add_zero] at h
  dsimp [b, c] at h
  linarith only [h]

end GreensCDRP.BridgeTimeParameterIntegral
end
