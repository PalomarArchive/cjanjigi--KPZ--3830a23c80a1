module

public import GreensCDRP.Chaos.Moment.TemperatureFourthNorm

import GreensCDRP.Analysis.MomentBridgeVolterra
import GreensCDRP.Chaos.Law.Root
import GreensCDRP.Computations.Provider.HeatSquareIntegral
import Mathlib.Tactic

/-!
# Volterra preparation for CDRP temperature increments

For `lem:betamoment` with E1, spatial integration of the squared heat-kernel bridge
density (`lem:int2`) produces the bridge Volterra kernel. Its elementary integral
(`lem:int1`) controls the forcing term; boundedness supplies integrability.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace GreensCDRP.Chaos.TemperatureMoment

private lemma heat_square_slice_integrable (t r : ℝ) (ht : 0 < t)
    (hr : r ∈ Set.Ioo 0 t) :
    Integrable (fun z : ℝ => heat (t - r) (0 - z) ^ 2 * heat r z ^ 2 / heat t 0 ^ 2) := by
  apply Integrable.of_integral_ne_zero
  rw [Provider.integral_heat_sq_mul_heat_sq_div_heat_sq t ht 0 r,
    Set.indicator_of_mem hr, mul_one]
  exact (div_pos (Real.sqrt_pos.mpr ht)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr
      (mul_pos (mul_pos Real.pi_pos (sub_pos.mpr hr.2)) hr.1)))).ne'

private lemma heat_square_slice_lintegral (t r : ℝ) (ht : 0 < t)
    (hr : r ∈ Set.Ioo 0 t) :
    (∫⁻ z : ℝ, ENNReal.ofReal
      ((heat (t - r) (0 - z) * heat r z / heat t 0) ^ 2)) =
        ENNReal.ofReal (Real.sqrt (t / (r * (t - r))) / (2 * Real.sqrt Real.pi)) := by
  simp_rw [div_pow, mul_pow]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (heat_square_slice_integrable t r ht hr)
    (Filter.Eventually.of_forall fun z => div_nonneg
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)),
    Provider.integral_heat_sq_mul_heat_sq_div_heat_sq t ht 0 r,
    Set.indicator_of_mem hr, mul_one]
  congr 1
  have hs : Real.sqrt (r * (t - r)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hr.1 (sub_pos.mpr hr.2))).ne'
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show Real.pi * (t - r) * r = Real.pi * (r * (t - r)) by ring,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div ht.le]
  field_simp [hs, hp]

/-- A bounded measurable nonnegative function is integrable against the CDRP
bridge Volterra kernel (`lem:betamoment`, E1, using `lem:int1`). -/
theorem bridge_kernel_integrable (T s M : ℝ) (g : ℝ → ℝ)
    (hs : s ∈ Set.Ioc (0 : ℝ) T) (hg : Measurable g)
    (hbd : ∀ r ∈ Set.Ioc (0 : ℝ) T, 0 ≤ g r ∧ g r ≤ M) :
    IntegrableOn (fun r => Real.sqrt (s / (r * (s - r))) * g r) (Set.Ioo 0 s) := by
  have hk := (Analysis.arcsinKernel_integrableOn s hs.1).const_mul (Real.sqrt s * max M 0)
  have hm : Measurable (fun r : ℝ => Real.sqrt (s / (r * (s - r))) * g r) :=
    (measurable_const.div (measurable_id'.mul (measurable_const.sub measurable_id'))).sqrt.mul hg
  refine hk.mono' hm.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hgr := hbd r ⟨hr.1, hr.2.le.trans hs.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hgr.1),
    Real.sqrt_div hs.1.le]
  calc Real.sqrt s / Real.sqrt (r * (s - r)) * g r
      ≤ Real.sqrt s / Real.sqrt (r * (s - r)) * max M 0 :=
        mul_le_mul_of_nonneg_left (hgr.2.trans (le_max_left _ _)) (by positivity)
    _ = Real.sqrt s * max M 0 * (1 / Real.sqrt (r * (s - r))) := by ring

private lemma bridge_kernel_integral (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun r => Real.sqrt (s / (r * (s - r)))) (Set.Ioo 0 s) ∧
      ∫ r in Set.Ioo 0 s, Real.sqrt (s / (r * (s - r))) = Real.pi * Real.sqrt s := by
  have heq : (fun r : ℝ => Real.sqrt (s / (r * (s - r)))) =
      fun r => Real.sqrt s * (1 / Real.sqrt (r * (s - r))) := by
    funext r
    rw [Real.sqrt_div hs.le]
    ring
  rw [heq]
  refine ⟨(Analysis.arcsinKernel_integrableOn s hs).const_mul _, ?_⟩
  rw [integral_const_mul, Analysis.integral_arcsinKernel s hs, mul_comm]

private lemma heat_square_slice_lintegral_le (s r : ℝ) (hs : 0 < s)
    (hr : r ∈ Set.Ioo 0 s) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((heat (s - r) (0 - z) * heat r z / heat s 0) ^ 2)) ≤
      ENNReal.ofReal ((1 + (2 * Real.sqrt Real.pi)⁻¹) *
        Real.sqrt (s / (r * (s - r)))) := by
  rw [heat_square_slice_lintegral s r hs hr]
  apply ENNReal.ofReal_le_ofReal
  rw [div_eq_mul_inv]
  nlinarith only [Real.sqrt_nonneg (s / (r * (s - r)))]

private lemma mixed_section_integral_bound (s U B : ℝ) (g : ℝ → ℝ)
    (hs : 0 < s) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hg0 : ∀ r ∈ Set.Ioo 0 s, 0 ≤ g r)
    (hgint : IntegrableOn (fun r => Real.sqrt (s / (r * (s - r))) * g r) (Set.Ioo 0 s)) :
    (∫⁻ q : ℝ × ℝ,
      if q.1 ∈ Set.Ioo 0 s then
        ENNReal.ofReal (2 * (heat (s - q.1) (0 - q.2) * heat q.1 q.2 / heat s 0) ^ 2 *
          (U + B * g q.1)) else 0) ≤
      ENNReal.ofReal (2 * (1 + (2 * Real.sqrt Real.pi)⁻¹) *
        (U * Real.pi * Real.sqrt s + B *
          ∫ r in Set.Ioo 0 s, Real.sqrt (s / (r * (s - r))) * g r)) := by
  let L : ℝ := 1 + (2 * Real.sqrt Real.pi)⁻¹
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hstep : ∀ r : ℝ,
      (∫⁻ z : ℝ, if r ∈ Set.Ioo 0 s then
        ENNReal.ofReal (2 * (heat (s - r) (0 - z) * heat r z / heat s 0) ^ 2 *
          (U + B * g r)) else 0) ≤
      (Set.Ioo 0 s).indicator (fun r =>
        ENNReal.ofReal (2 * L * (Real.sqrt (s / (r * (s - r))) * (U + B * g r)))) r := by
    intro r
    by_cases hr : r ∈ Set.Ioo 0 s
    · simp only [hr, ↓reduceIte, Set.indicator_of_mem hr]
      have hgr := hg0 r hr
      have hc : 0 ≤ 2 * (U + B * g r) := by positivity
      have heq : (fun z : ℝ => ENNReal.ofReal
          (2 * (heat (s - r) (0 - z) * heat r z / heat s 0) ^ 2 * (U + B * g r))) =
          fun z => ENNReal.ofReal (2 * (U + B * g r)) *
            ENNReal.ofReal ((heat (s - r) (0 - z) * heat r z / heat s 0) ^ 2) := by
        funext z
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        ring
      rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (2 * (U + B * g r)) *
          (∫⁻ z : ℝ, ENNReal.ofReal
            ((heat (s - r) (0 - z) * heat r z / heat s 0) ^ 2))
          ≤ ENNReal.ofReal (2 * (U + B * g r)) *
            ENNReal.ofReal (L * Real.sqrt (s / (r * (s - r)))) := by
              gcongr
              exact heat_square_slice_lintegral_le s r hs hr
        _ = _ := by
          rw [← ENNReal.ofReal_mul hc]
          congr 1
          ring
    · simp only [hr, ↓reduceIte, lintegral_zero, Set.indicator_of_notMem hr, le_refl]
  have hK := (bridge_kernel_integral s hs).1
  have hF : IntegrableOn (fun r => 2 * L *
      (Real.sqrt (s / (r * (s - r))) * (U + B * g r))) (Set.Ioo 0 s) := by
    have heq : (fun r => 2 * L * (Real.sqrt (s / (r * (s - r))) * (U + B * g r))) =
        fun r => (2 * L * U) * Real.sqrt (s / (r * (s - r))) +
          (2 * L * B) * (Real.sqrt (s / (r * (s - r))) * g r) := by
      funext r
      ring
    rw [heq]
    exact (hK.const_mul _).add (hgint.const_mul _)
  calc (∫⁻ q : ℝ × ℝ, if q.1 ∈ Set.Ioo 0 s then
        ENNReal.ofReal (2 * (heat (s - q.1) (0 - q.2) * heat q.1 q.2 / heat s 0) ^ 2 *
          (U + B * g q.1)) else 0)
      ≤ ∫⁻ r : ℝ, ∫⁻ z : ℝ, if r ∈ Set.Ioo 0 s then
          ENNReal.ofReal (2 * (heat (s - r) (0 - z) * heat r z / heat s 0) ^ 2 *
            (U + B * g r)) else 0 := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_le _
    _ ≤ ∫⁻ r : ℝ, (Set.Ioo 0 s).indicator (fun r =>
          ENNReal.ofReal (2 * L * (Real.sqrt (s / (r * (s - r))) * (U + B * g r)))) r :=
        lintegral_mono hstep
    _ = ENNReal.ofReal (∫ r in Set.Ioo 0 s,
          2 * L * (Real.sqrt (s / (r * (s - r))) * (U + B * g r))) := by
        rw [lintegral_indicator measurableSet_Ioo,
          ofReal_integral_eq_lintegral_ofReal hF]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hgr := hg0 r hr
        positivity
    _ = _ := by
        congr 1
        have heq : (fun r => 2 * L * (Real.sqrt (s / (r * (s - r))) * (U + B * g r))) =
            fun r => (2 * L * U) * Real.sqrt (s / (r * (s - r))) +
              (2 * L * B) * (Real.sqrt (s / (r * (s - r))) * g r) := by
          funext r
          ring
        rw [heq, integral_add (hK.const_mul _) (hgint.const_mul _),
          integral_const_mul, integral_const_mul, (bridge_kernel_integral s hs).2]
        dsimp only [L]
        ring

/-- The squared CDRP temperature-difference seminorm satisfies the bridge-kernel
Volterra inequality (`lem:betamoment`, E1). The moment envelope bounds its forcing term. -/
theorem difference_volterra {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (G : (r : ℝ) → 0 ≤ r → MeasurableSpace Ω) (hG : IsNoiseCompatible P W 0 G)
    (J : walshDomain P 0 G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W 0 G J)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (p β₁ β₂ T d : ℝ) (hp : 2 ≤ p) (hd : 0 ≤ d) (V₁ V₂ : ℝ → ℝ → Lp ℝ 2 P)
    (hV₁ : ∀ r z, 0 ≤ r → HasChaosSeriesSum P I β₁
      (fun k q => rhoK k 0 0 r z q / heat r z) (V₁ r z))
    (hV₂ : ∀ r z, 0 ≤ r → HasChaosSeriesSum P I β₂
      (fun k q => rhoK k 0 0 r z q / heat r z) (V₂ r z))
    (g : ℝ → ℝ)
    (hg : ∀ r ∈ Set.Ioc (0 : ℝ) T,
      g r = (eLpNorm (fun ω => V₁ r 0 ω - V₂ r 0 ω) (ENNReal.ofReal p) P).toReal ^ 2)
    (hdfin : ∀ r ∈ Set.Ioc (0 : ℝ) T,
      eLpNorm (fun ω => V₁ r 0 ω - V₂ r 0 ω) (ENNReal.ofReal p) P ≠ ⊤)
    (h2fin : ∀ r ∈ Set.Ioc (0 : ℝ) T,
      eLpNorm (fun ω => 1 + V₂ r 0 ω) (ENNReal.ofReal p) P ≠ ⊤)
    (h2bd : ∀ r ∈ Set.Ioc (0 : ℝ) T,
      (eLpNorm (fun ω => 1 + V₂ r 0 ω) (ENNReal.ofReal p) P).toReal ^ 2 ≤ d)
    (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) T)
    (hgint : IntegrableOn (fun r => Real.sqrt (s / (r * (s - r))) * g r) (Set.Ioo 0 s)) :
    eLpNorm (fun ω => V₁ s 0 ω - V₂ s 0 ω) (ENNReal.ofReal p) P ^ 2 ≤
      (ENNReal.ofReal (p - 1) *
        eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (ProbabilityTheory.gaussianReal 0 1) ^ 2) *
      ENNReal.ofReal (2 * (1 + (2 * Real.sqrt Real.pi)⁻¹) *
        ((β₁ - β₂) ^ 2 * d * Real.pi * Real.sqrt s + β₁ ^ 2 *
          ∫ r in Set.Ioo 0 s, Real.sqrt (s / (r * (s - r))) * g r)) := by
  -- Use the mild equation and the Walsh moment inequality for the difference.
  obtain ⟨X₁, X₂, hX₁, hX₂, hwalsh⟩ := difference_walsh_bound
    P W hW G hG J hJ I hI p β₁ β₂ hp V₁ V₂ hV₁ hV₂ s hs.1
  let Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))) :=
    β₁ • (X₁ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) -
      β₂ • (X₂ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
  have hYprod : (Y : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      fun z => β₁ * ((X₁ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
          Ω × (ℝ × ℝ) → ℝ) z -
        β₂ * ((X₂ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
          Ω × (ℝ × ℝ) → ℝ) z := by
    filter_upwards [Lp.coeFn_sub
      (β₁ • (X₁ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))
      (β₂ • (X₂ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))),
      Lp.coeFn_smul β₁ (X₁ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))),
      Lp.coeFn_smul β₂ (X₂ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))] with z hz h₁ h₂
    rw [hz, Pi.sub_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := P)).quasiMeasurePreserving.ae hYprod
  have hYq := Measure.ae_ae_of_ae_prod hswap
  have hnorm : walshMNormSq P (ENNReal.ofReal p) Y ≤
      ∫⁻ q : ℝ × ℝ, if q.1 ∈ Set.Ioo 0 s then
        ENNReal.ofReal (2 * (heat (s - q.1) (0 - q.2) * heat q.1 q.2 / heat s 0) ^ 2 *
          ((β₁ - β₂) ^ 2 * d + β₁ ^ 2 * g q.1)) else 0 := by
    rw [walshMNormSq_eq]
    refine lintegral_mono_ae ?_
    filter_upwards [hX₁, hX₂, hYq] with q hq₁ hq₂ hqY
    have hsect : (fun ω => (Y : Ω × (ℝ × ℝ) → ℝ) (ω, q)) =ᵐ[P]
        fun ω => (Set.Ioo 0 s).indicator (fun _ => (1 : ℝ)) q.1 *
          ((heat (s - q.1) (0 - q.2) * heat q.1 q.2 / heat s 0) * (β₁ - β₂) *
              (1 + V₂ q.1 q.2 ω) +
            (heat (s - q.1) (0 - q.2) * heat q.1 q.2 / heat s 0) * β₁ *
              (V₁ q.1 q.2 ω - V₂ q.1 q.2 ω)) := by
      filter_upwards [hq₁, hq₂, hqY] with ω hω₁ hω₂ hωY
      rw [show (q, ω).swap = (ω, q) from rfl] at hωY
      rw [hωY, hω₁, hω₂]
      ring
    rw [eLpNorm_congr_ae hsect]
    -- The joint shear law reduces both section norms to the root at spatial zero.
    by_cases hq : q.1 ∈ Set.Ioo 0 s
    · simp only [hq, ↓reduceIte, Set.indicator_of_mem hq, one_mul]
      have hrT : q.1 ∈ Set.Ioc (0 : ℝ) T := ⟨hq.1, hq.2.le.trans hs.2⟩
      have hpos := normalized_chaos_root_identDistrib P W I 0 0 q.1 q.2 β₂
        (V₂ q.1 q.2) (V₂ q.1 0) hW (fun k _ => hI k) hq.1
        (by simpa only [sub_zero] using hV₂ q.1 q.2 hq.1.le)
        (by simpa only [sub_zero] using hV₂ q.1 0 hq.1.le)
      have hposnorm := hpos.eLpNorm_eq (ENNReal.ofReal p)
      have hdiffnorm := root_difference_norm P W I hW hI β₁ β₂ p V₁ V₂ hV₁ hV₂
        q.1 q.2 hq.1
      have hpz : eLpNorm (fun ω => 1 + V₂ q.1 q.2 ω) (ENNReal.ofReal p) P ≠ ⊤ := by
        rw [hposnorm]
        exact h2fin q.1 hrT
      have hdz : eLpNorm (fun ω => V₁ q.1 q.2 ω - V₂ q.1 q.2 ω)
          (ENNReal.ofReal p) P ≠ ⊤ := by
        rw [hdiffnorm]
        exact hdfin q.1 hrT
      refine (scaled_add_square P p (by linarith)
        (fun ω => 1 + V₂ q.1 q.2 ω)
        (fun ω => V₁ q.1 q.2 ω - V₂ q.1 q.2 ω) hpz hdz
        ((heat (s - q.1) (0 - q.2) * heat q.1 q.2 / heat s 0) * (β₁ - β₂))
        ((heat (s - q.1) (0 - q.2) * heat q.1 q.2 / heat s 0) * β₁)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [hposnorm, hdiffnorm, ← hg q.1 hrT]
      have h₂ := h2bd q.1 hrT
      have hmul := mul_le_mul_of_nonneg_left h₂
        (sq_nonneg ((heat (s - q.1) (0 - q.2) * heat q.1 q.2 / heat s 0) * (β₁ - β₂)))
      nlinarith only [hmul]
    · simp only [hq, ↓reduceIte, Set.indicator_of_notMem hq, zero_mul,
        eLpNorm_fun_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), le_refl]
  have hg0 : ∀ r ∈ Set.Ioo 0 s, 0 ≤ g r := by
    intro r hr
    rw [hg r ⟨hr.1, hr.2.le.trans hs.2⟩]
    exact sq_nonneg _
  -- Integrate the squared bridge density in space, then the forcing kernel in time.
  have hb := mixed_section_integral_bound s ((β₁ - β₂) ^ 2 * d) (β₁ ^ 2) g
    hs.1 (by positivity) (sq_nonneg _) hg0 hgint
  exact hwalsh.trans (mul_le_mul_right (hnorm.trans hb) _)
end GreensCDRP.Chaos.TemperatureMoment

end
