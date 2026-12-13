module

public import GreensCDRP.Chaos.Moment.FixedConcatenation
import GreensCDRP.Chaos.Law.Root
import GreensCDRP.Chaos.Positivity.NegativeMoment
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Noise.BandIndep
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.WalshChaos.RnFieldMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # Negative-moment submultiplicativity

Brownian-bridge averaging, Jensen, independence of the two noise intervals, and
spatial invariance, as specified in the amendment of E13/D2 to `prop:rncont`(iii)
(arXiv:2208.11255v3, lines 963–967 and 1008–1018).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Fixed-endpoint CDRP kernels have the centered root law (`lem:cov`,
arXiv:2208.11255v3, lines 552–697). -/
theorem isRnField_eval_root_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : IsNormalizedGreenField P W Z) (s y t x β : ℝ) (hst : s < t) :
    IdentDistrib (fun ω => Z ω (⟨(s, y, t, x), hst.le⟩, β))
      (fun ω => Z ω (⟨(0, 0, t - s, 0), (sub_pos.mpr hst).le⟩, β)) P P := by
  obtain ⟨hm, I, hI, hpt⟩ := hZ
  obtain ⟨V, hV, he⟩ := (hpt s y t x β hst.le).1 hst
  obtain ⟨V₀, hV₀, he₀⟩ :=
    (hpt 0 0 (t - s) 0 β (sub_pos.mpr hst).le).1 (sub_pos.mpr hst)
  have hroot := normalized_chaos_root_identDistrib P W I s y t x β V V₀ hW
    (fun k _ => hI k) hst hV (by simpa only [sub_zero] using hV₀)
  exact (IdentDistrib.of_ae_eq ((ContinuousMap.measurable_eval _).comp hm).aemeasurable he).trans
    (hroot.trans (IdentDistrib.of_ae_eq
      ((ContinuousMap.measurable_eval _).comp hm).aemeasurable he₀).symm)

/-- Each strictly positive-duration CDRP kernel has an integrable negative real power
(`lem:mombd`, arXiv:2208.11255v3, lines 699–718). -/
theorem isRnField_integrable_negative_power {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : IsNormalizedGreenField P W Z) (q : ℝ) (hq : 0 < q)
    (s y t x β : ℝ) (hst : s < t) :
    Integrable (fun ω => Z ω (⟨(s, y, t, x), hst.le⟩, β) ^ (-q)) P := by
  obtain ⟨_, I, hI, hpt⟩ := hZ
  obtain ⟨V, hV, he⟩ := (hpt s y t x β hst.le).1 hst
  obtain ⟨C, _, hb⟩ := normalized_chaos_uniform_negative_moment q (max 1 |β|)
    (t - s) hq (lt_max_of_lt_left zero_lt_one) (sub_pos.mpr hst)
  obtain ⟨_, _, hi, _⟩ := hb Ω P W hW I hI s y t x β V hst.le le_rfl
    (le_max_right _ _) hV
  exact hi.congr (he.symm.fun_comp (fun z : ℝ => z ^ (-q)))

private lemma negative_power_jensen {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (q : ℝ) (hq : 0 < q)
    (hf : ∀ᵐ z ∂μ, 0 < f z) (hi : Integrable f μ)
    (hqi : Integrable (fun z => f z ^ (-q)) μ) (ha : 0 < ∫ z, f z ∂μ) :
    (∫ z, f z ∂μ) ^ (-q) ≤ ∫ z, f z ^ (-q) ∂μ := by
  -- The supporting affine function for x ↦ x⁻ᑫ at its positive mean proves Jensen.
  let a := ∫ z, f z ∂μ
  have htangent : ∀ᵐ z ∂μ,
      a ^ (-q) * (1 - q * (f z / a - 1)) ≤ f z ^ (-q) := by
    filter_upwards [hf] with z hz
    have hratio : 0 < f z / a := div_pos hz ha
    have hlog := Real.log_le_sub_one_of_pos hratio
    have hexp := Real.add_one_le_exp (-q * Real.log (f z / a))
    have hline : 1 - q * (f z / a - 1) ≤ (f z / a) ^ (-q) := by
      rw [Real.rpow_def_of_pos hratio]
      calc
        1 - q * (f z / a - 1) ≤ -q * Real.log (f z / a) + 1 := by
          nlinarith only [mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hq.le)]
        _ ≤ Real.exp (-q * Real.log (f z / a)) := hexp
        _ = _ := congrArg Real.exp (mul_comm _ _)
    calc
      a ^ (-q) * (1 - q * (f z / a - 1)) ≤ a ^ (-q) * (f z / a) ^ (-q) :=
        mul_le_mul_of_nonneg_left hline (Real.rpow_pos_of_pos ha _).le
      _ = f z ^ (-q) := by
        rw [Real.div_rpow hz.le ha.le]
        exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne'
  have hsmall : Integrable (fun z => f z / a - 1) μ :=
    (hi.div_const a).sub (integrable_const 1)
  have hscaled : Integrable (fun z => q * (f z / a - 1)) μ := hsmall.const_mul q
  have hleft : Integrable (fun z => a ^ (-q) * (1 - q * (f z / a - 1))) μ :=
    ((integrable_const 1).sub hscaled).const_mul _
  have hbound := integral_mono_ae hleft hqi htangent
  rw [integral_const_mul, integral_sub (integrable_const 1) hscaled, integral_const_mul,
    integral_sub (hi.div_const a) (integrable_const 1), integral_div] at hbound
  dsimp only [a] at hbound
  simpa only [integral_const, probReal_univ, one_smul, div_self ha.ne',
    sub_self, mul_zero, sub_zero, mul_one] using hbound

private lemma independent_interval_powers {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z)
    (u v z q : ℝ) (hu : 0 < u) (hv : 0 < v) :
    IndepFun (fun ω => Z ω (⟨(0, 0, u, z), hu.le⟩, 1) ^ (-q))
      (fun ω => Z ω (⟨(u, z, u + v, 0), (lt_add_of_pos_right u hv).le⟩, 1) ^ (-q)) P := by
  have hm₁ := (measurable_noiseSigma_rnField_apply P W Z hZ 0 0 u z 1 hu).pow_const (-q)
  have hm₂ := (measurable_noiseSigma_rnField_apply P W Z hZ u z (u + v) 0 1
    (lt_add_of_pos_right u hv)).pow_const (-q)
  have hm₂' := hm₂.mono (noiseSigma_mono P W
    (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right u hv)) (EReal.coe_lt_top u) le_rfl le_top) le_rfl
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le
    (indep_noiseSigma_noiseSigma_top P W hW 0 u (EReal.coe_lt_coe_iff.mpr hu))
    hm₁.comap_le hm₂'.comap_le

/-- Negative CDRP root moments are submultiplicative for positive durations
(E13/D2, amended 2026-12-08, supplying `prop:rncont`(iii),
arXiv:2208.11255v3, lines 963–967 and 1008–1018). All three moments are integrable. -/
theorem isRnField_negative_moment_submultiplicative {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z)
    (q u v : ℝ) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) :
    Integrable (fun ω => Z ω (⟨(0, 0, u, 0), hu.le⟩, 1) ^ (-q)) P ∧
    Integrable (fun ω => Z ω (⟨(0, 0, v, 0), hv.le⟩, 1) ^ (-q)) P ∧
    Integrable (fun ω => Z ω (⟨(0, 0, u + v, 0), (add_pos hu hv).le⟩, 1) ^ (-q)) P ∧
    (∫ ω, Z ω (⟨(0, 0, u + v, 0), (add_pos hu hv).le⟩, 1) ^ (-q) ∂P) ≤
      (∫ ω, Z ω (⟨(0, 0, u, 0), hu.le⟩, 1) ^ (-q) ∂P) *
        (∫ ω, Z ω (⟨(0, 0, v, 0), hv.le⟩, 1) ^ (-q) ∂P) := by
  let μ := (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal
    (heat (u + v - u) (0 - z) * heat (u - 0) (z - 0) / heat (u + v - 0) (0 - 0)))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_bridge_split 0 0 u (u + v) 0 hu
    (lt_add_of_pos_right u hv)
  let F : Ω → ℝ → ℝ := fun ω z =>
    Z ω (⟨(u, z, u + v, 0), (lt_add_of_pos_right u hv).le⟩, 1) *
      Z ω (⟨(0, 0, u, z), hu.le⟩, 1)
  let G : Ω → ℝ → ℝ := fun ω z => F ω z ^ (-q)
  have hmi := isRnField_integrable_negative_power P W hW Z hZ q hq
  have hiu := hmi 0 0 u 0 1 hu
  have hiv := hmi 0 0 v 0 1 hv
  have his := hmi 0 0 (u + v) 0 1 (add_pos hu hv)
  refine ⟨hiu, hiv, his, ?_⟩
  have hpos := isRnField_ae_positive Ω P W hW Z hZ
  -- Independence and spatial invariance identify each averaged negative moment.
  have hsection (z : ℝ) : Integrable (fun ω => G ω z) P ∧
      (∫ ω, G ω z ∂P) =
        (∫ ω, Z ω (⟨(0, 0, u, 0), hu.le⟩, 1) ^ (-q) ∂P) *
          (∫ ω, Z ω (⟨(0, 0, v, 0), hv.le⟩, 1) ^ (-q) ∂P) := by
    have h₁ := hmi 0 0 u z 1 hu
    have h₂ := hmi u z (u + v) 0 1 (lt_add_of_pos_right u hv)
    have hind := independent_interval_powers P W hW Z hZ u v z q hu hv
    have he : (fun ω => G ω z) =ᵐ[P] fun ω =>
        Z ω (⟨(0, 0, u, z), hu.le⟩, 1) ^ (-q) *
          Z ω (⟨(u, z, u + v, 0), (lt_add_of_pos_right u hv).le⟩, 1) ^ (-q) := by
      filter_upwards [hpos] with ω hω
      dsimp only [G, F]
      rw [Real.mul_rpow (hω _ _ _ _ _ _).le (hω _ _ _ _ _ _).le, mul_comm]
    have hd₁ := (isRnField_eval_root_identDistrib P W hW Z hZ 0 0 u z 1 hu).comp
      (measurable_id.pow_const (-q))
    have hd₂ := (isRnField_eval_root_identDistrib P W hW Z hZ u z (u + v) 0 1
      (lt_add_of_pos_right u hv)).comp (measurable_id.pow_const (-q))
    have hvtime : u + v - u = v := by ring
    simp only [sub_zero] at hd₁
    simp only [hvtime] at hd₂
    refine ⟨(hind.integrable_mul h₁ h₂).congr he.symm, ?_⟩
    rw [integral_congr_ae he,
      hind.integral_fun_mul_eq_mul_integral h₁.aestronglyMeasurable h₂.aestronglyMeasurable]
    exact congrArg₂ (fun a b : ℝ => a * b) hd₁.integral_eq hd₂.integral_eq
  -- Joint measurability and the constant section integral justify Fubini.
  have hFm : Measurable (Function.uncurry F) := by
    have hm : Measurable (fun p : ℝ × Ω => F p.2 p.1) :=
      measurable_uncurry_of_continuous_of_measurable (u := fun z ω => F ω z)
        (fun ω => by
          dsimp only [F]
          apply Continuous.mul
          · exact (Z ω).continuous.comp
              (show Continuous (fun z : ℝ =>
                ((⟨(u, z, u + v, 0), (lt_add_of_pos_right u hv).le⟩ : ↥timeOrderedQuadruples),
                  (1 : ℝ))) by fun_prop)
          · exact (Z ω).continuous.comp
              (show Continuous (fun z : ℝ =>
                ((⟨(0, 0, u, z), hu.le⟩ : ↥timeOrderedQuadruples), (1 : ℝ))) by fun_prop))
        (fun z => ((ContinuousMap.measurable_eval _).comp hZ.1).mul
          ((ContinuousMap.measurable_eval _).comp hZ.1))
    exact hm.comp measurable_swap
  have hGm : Measurable (Function.uncurry G) := hFm.pow_const (-q)
  have hGi : Integrable (Function.uncurry G) (P.prod μ) := by
    apply (integrable_prod_iff' hGm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z => (hsection z).1, ?_⟩
    have hn : (fun z => ∫ ω, ‖G ω z‖ ∂P) = fun _ : ℝ =>
        (∫ ω, Z ω (⟨(0, 0, u, 0), hu.le⟩, 1) ^ (-q) ∂P) *
          (∫ ω, Z ω (⟨(0, 0, v, 0), hv.le⟩, 1) ^ (-q) ∂P) := by
      funext z
      calc
        (∫ ω, ‖G ω z‖ ∂P) = ∫ ω, G ω z ∂P := by
          apply integral_congr_ae
          filter_upwards [hpos] with ω hp
          exact Real.norm_of_nonneg (Real.rpow_nonneg
            (mul_nonneg (hp _ _ _ _ _ _).le (hp _ _ _ _ _ _).le) _)
        _ = _ := (hsection z).2
    change Integrable (fun z => ∫ ω, ‖G ω z‖ ∂P) μ
    rw [hn]
    exact integrable_const _
  have hCK := isRnField_bridge_split P W hW Z hZ 0 0 u (u + v) 0 1 hu
    (lt_add_of_pos_right u hv) one_ne_zero
  -- Jensen for x⁻ᑫ on the bridge, followed by integration over the noise.
  have hjensen : ∀ᵐ ω ∂P,
      Z ω (⟨(0, 0, u + v, 0), (add_pos hu hv).le⟩, 1) ^ (-q) ≤ ∫ z, G ω z ∂μ := by
    filter_upwards [hCK, hpos, hGi.prod_right_ae] with ω hω hp hgi
    have hmean : 0 < ∫ z, F ω z ∂μ := by
      rw [← hω.2]
      exact hp _ _ _ _ _ _
    rw [hω.2]
    exact negative_power_jensen μ (F ω) q hq
      (ae_of_all _ fun z => mul_pos (hp _ _ _ _ _ _) (hp _ _ _ _ _ _)) hω.1 hgi hmean
  calc
    _ ≤ ∫ ω, ∫ z, G ω z ∂μ ∂P := integral_mono_ae his hGi.integral_prod_left hjensen
    _ = ∫ z, ∫ ω, G ω z ∂P ∂μ := integral_integral_swap hGi
    _ = _ := by simp only [(hsection _).2, integral_const, probReal_univ, one_smul]

end GreensCDRP

end
