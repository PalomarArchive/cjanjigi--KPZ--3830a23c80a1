module

public import PathLaws.Brownian.MeasureTransport
public import PathLaws.Queues.BasicAux
public import PathLaws.Frozen.KH.Queues.IsReciprocalExponentialFunctional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

/-! Analytic steps for the full-Burke derivation of H, `lem:int_Gamma`. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.ExponentialFunctional

private theorem integral_domain_of_left_slope
    (β : Queues.PositiveTemperature) (lam : ℝ) (hlam : 0 < lam)
    (w : C(ℝ, ℝ)) (hw : Tendsto (fun x => w x / x) atBot (𝓝 0)) :
    IntegrableOn (fun x => Real.exp (Real.sqrt 2 * β.val * w x + lam * β.val * x))
      (Iic 0) ∧
    0 < (∫ x in Iic 0, Real.exp (Real.sqrt 2 * β.val * w x + lam * β.val * x)) := by
  -- Sublinearity leaves half the strictly positive drift on the left tail.
  have hc : 0 < lam * β.val := mul_pos hlam β.property
  have hlim : Tendsto (fun x => Real.sqrt 2 * β.val * (w x / x) + lam * β.val)
      atBot (𝓝 (lam * β.val)) := by
    simpa only [mul_zero, zero_add] using
      (hw.const_mul (Real.sqrt 2 * β.val)).add_const (lam * β.val)
  have htail : ∀ᶠ x in atBot,
      ‖Real.exp (Real.sqrt 2 * β.val * w x + lam * β.val * x)‖ ≤
        Real.exp ((lam * β.val / 2) * x) := by
    filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self hc)),
      eventually_lt_atBot (0 : ℝ)] with x hx hxneg
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have he : (Real.sqrt 2 * β.val * (w x / x) + lam * β.val) * x =
        Real.sqrt 2 * β.val * w x + lam * β.val * x := by
      field_simp [hxneg.ne]
    have hmul := mul_le_mul_of_nonpos_right hx.le hxneg.le
    rwa [he] at hmul
  -- Continuity supplies the compact remainder, and the integrand is positive.
  have hi := Queues.integrableOn_Iic_of_exponential_tail
    (Real.continuous_exp.comp ((continuous_const.mul w.continuous).add
      (continuous_const.mul continuous_id))) (half_pos hc) htail 0
  have : NeZero (volume (Iic (0 : ℝ))) := ⟨by simp⟩
  exact ⟨hi, integral_exp_pos hi⟩

/-- Brownian sublinearity supplies finiteness and positivity before the
functional of H, `lem:int_Gamma`, is evaluated. -/
theorem ae_integral_domain {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B P)
    (β : Queues.PositiveTemperature) (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ω ∂P,
      IntegrableOn (fun x => Real.exp (Real.sqrt 2 * β.val * B ω x + lam * β.val * x))
        (Iic 0) ∧
      0 < (∫ x in Iic 0, Real.exp (Real.sqrt 2 * β.val * B ω x + lam * β.val * x)) := by
  -- Use the accepted common two-sided linear bound for one Brownian path.
  have hg := brownian_two_sided_ae_linear_growth_provider P
    (fun _ : Fin 1 => B) (fun _ => hB.1) (fun _ => hB.2.1)
  filter_upwards [hg] with ω hω
  apply integral_domain_of_left_slope β lam hlam (B ω)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hR⟩ := (hω (ε / 2) (half_pos hε)).1
  filter_upwards [eventually_le_atBot (-max (R : ℝ) 1)] with x hx
  have hxneg : x < 0 := hx.trans_lt (neg_neg_of_pos
    (zero_lt_one.trans_le (le_max_right (R : ℝ) 1)))
  have hRx : (R : ℝ) ≤ |x| := by
    rw [abs_of_neg hxneg]
    linarith only [hx, le_max_left (R : ℝ) 1]
  have hb := hR 0 x hRx
  rw [Real.dist_eq, sub_zero, abs_div]
  exact ((div_le_iff₀ (abs_pos.mpr hxneg.ne)).mpr hb).trans_lt (half_lt_self hε)

/-- Reflection followed by the time change `t = lam² (-x)` gives the
guarded integral scaling used in H, `lem:int_Gamma`. -/
theorem integral_rescale (β : Queues.PositiveTemperature) (lam : ℝ) (hlam : 0 < lam)
    (w : C(ℝ, ℝ))
    (hi : IntegrableOn
      (fun x => Real.exp (Real.sqrt 2 * β.val * w x + lam * β.val * x)) (Iic 0)) :
    IntegrableOn (fun t => Real.exp ((β.val / lam) *
      (rescaleBrownianPath (-(lam ^ 2)⁻¹) (Real.sqrt 2 * lam) w t - t))) (Ioi 0) ∧
    (∫ t in Ioi 0, Real.exp ((β.val / lam) *
      (rescaleBrownianPath (-(lam ^ 2)⁻¹) (Real.sqrt 2 * lam) w t - t))) =
      lam ^ 2 * ∫ x in Iic 0,
        Real.exp (Real.sqrt 2 * β.val * w x + lam * β.val * x) := by
  -- Reflection preserves Lebesgue measure; the endpoint has zero measure.
  have hpre : (fun x : ℝ => -x) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by
    ext x
    exact neg_lt_zero
  have hr : IntegrableOn
      (fun t => Real.exp (Real.sqrt 2 * β.val * w (-t) - lam * β.val * t)) (Ioi 0) := by
    have h := ((volume.measurePreserving_neg).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr (hi.mono_set Iio_subset_Iic_self)
    simpa only [hpre, mul_neg, ← sub_eq_add_neg, Function.comp_def] using h
  have heq : (∫ x in Iic 0, Real.exp (Real.sqrt 2 * β.val * w x + lam * β.val * x)) =
      ∫ t in Ioi 0, Real.exp (Real.sqrt 2 * β.val * w (-t) - lam * β.val * t) := by
    rw [integral_Iic_eq_integral_Iio]
    simpa only [hpre, mul_neg, ← sub_eq_add_neg, Function.comp_def] using
      ((volume.measurePreserving_neg).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun x => Real.exp (Real.sqrt 2 * β.val * w x + lam * β.val * x)) (Iio 0)).symm
  -- Dilation contributes its positive Jacobian lam².
  have hpos : 0 < (lam ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hlam)
  have hexp (t : ℝ) :
      Real.exp ((β.val / lam) *
        (rescaleBrownianPath (-(lam ^ 2)⁻¹) (Real.sqrt 2 * lam) w t - t)) =
      Real.exp (Real.sqrt 2 * β.val * w (-((lam ^ 2)⁻¹ * t)) -
        lam * β.val * ((lam ^ 2)⁻¹ * t)) := by
    change Real.exp ((β.val / lam) *
      (Real.sqrt 2 * lam * w (-(lam ^ 2)⁻¹ * t) - t)) = _
    rw [neg_mul]
    congr 1
    field_simp [hlam.ne']
  constructor
  · simp_rw [hexp]
    exact (integrableOn_Ioi_comp_mul_left_iff _ 0 hpos).mpr
      (by simpa only [mul_zero] using hr)
  · simp_rw [hexp]
    rw [integral_comp_mul_left_Ioi
      (fun t => Real.exp (Real.sqrt 2 * β.val * w (-t) - lam * β.val * t))
      0 hpos, mul_zero, smul_eq_mul, inv_inv, ← heq]

/-- The reflected and rescaled Brownian path has diffusivity two, the same
as the sum of Z's independent inputs; H, `lem:int_Gamma`. -/
theorem rescaled_brownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B P)
    (lam : ℝ) (hlam : 0 < lam) :
    is_two_sided_brownian_with_drift
      (fun ω => rescaleBrownianPath (-(lam ^ 2)⁻¹) (Real.sqrt 2 * lam) (B ω)) P 2 0 := by
  have hd := (isTwoSidedBrownianReal_iff_drift_one_zero_provider P B).mp hB
  have hs := is_two_sided_brownian_with_drift_rescale_provider P B 1 0 hd
    (-(lam ^ 2)⁻¹) (Real.sqrt 2 * lam)
    (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hlam.ne')))
    (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' hlam.ne')
  have hvariance : (Real.sqrt 2 * lam) ^ 2 * |-(lam ^ 2)⁻¹| * 1 = 2 := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hlam)), mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  simpa only [hvariance, mul_zero] using hs

/-- The inverse unit-gap integral admits a measurable representative from
its integrable, strictly positive domain; Z, `eq:Z`, `eq:vertical`.
The representative has no prescribed meaning outside that domain. -/
theorem exists_measurable_representative (θ : Queues.PositiveTemperature) :
    ∃ F : C(ℝ, ℝ) → ℝ, Measurable F ∧
      ∀ w : C(ℝ, ℝ),
        IntegrableOn (fun t => Real.exp (θ.val * (w t - t))) (Ioi 0) →
        0 < (∫ t in Ioi 0, Real.exp (θ.val * (w t - t))) →
        F w = (∫ t in Ioi 0, Real.exp (θ.val * (w t - t)))⁻¹ := by
  -- Measurability of the integral domain follows from the joint integrand.
  let S : Set C(ℝ, ℝ) := {w |
    IntegrableOn (fun t => Real.exp (θ.val * (w t - t))) (Ioi 0) ∧
    0 < (∫ t in Ioi 0, Real.exp (θ.val * (w t - t)))}
  have hj : Continuous (fun z : C(ℝ, ℝ) × ℝ => Real.exp (θ.val * (z.1 z.2 - z.2))) := by
    fun_prop
  have hm : Measurable (fun w : C(ℝ, ℝ) =>
      ∫ t in Ioi 0, Real.exp (θ.val * (w t - t))) :=
    hj.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hS : MeasurableSet S :=
    (measurableSet_integrable hj.measurable.stronglyMeasurable).inter
      (measurableSet_lt measurable_const hm)
  -- Only the subtype functional is defined by the inverse-integral formula.
  have hsub : Measurable (fun w : S =>
      (∫ t in Ioi 0, Real.exp (θ.val * (w.val t - t)))⁻¹) :=
    (hm.comp measurable_subtype_coe).inv
  obtain ⟨F, hF, hspec⟩ := (MeasurableEmbedding.subtype_coe hS).exists_measurable_extend
    hsub (fun _ => inferInstance)
  refine ⟨F, hF, fun w hi hp => ?_⟩
  exact congrFun hspec (⟨w, hi, hp⟩ : S)

end PathLaws.StationaryOCY.ExponentialFunctional
