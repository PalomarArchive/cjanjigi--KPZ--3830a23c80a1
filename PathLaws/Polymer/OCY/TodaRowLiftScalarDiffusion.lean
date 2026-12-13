module

public import PathLaws.Polymer.OCY.TodaRowLiftSharedNoise
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # The independent scalar in the Toda row lift

O'Connell, Section 8: centering the fresh scalar increment leaves its second
order Taylor remainder. The remainder is evaluated on a fixed Gaussian law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY

/-- O'Connell, Section 8: Taylor's integral remainder in a fixed coordinate,
with its interval integrability certificate, remains valid at every base point. -/
theorem row_scalar_taylor_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (p e : E) (s : ℝ) :
    let D := fun q => fderiv ℝ (fun x => fderiv ℝ g x e) q e
    IntervalIntegrable (fun u : ℝ => (1 - u) * D (p + (u * s) • e)) volume 0 1 ∧
      g (p + s • e) - g p - s * fderiv ℝ g p e =
        s ^ 2 * ∫ u : ℝ in 0..1, (1 - u) * D (p + (u * s) • e) := by
  intro D
  let d := fun x => fderiv ℝ g x e
  have hd : ContDiff ℝ ∞ d :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hD : Continuous D :=
    ((hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hi : IntervalIntegrable
      (fun u : ℝ => (1 - u) * D (p + (u * s) • e)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.sub continuous_id).mul
      (hD.comp (continuous_const.add ((continuous_id.mul_const s).smul continuous_const)))
  refine ⟨hi, ?_⟩
  -- Differentiate the corrected primitive; its first order terms cancel.
  have hline (u : ℝ) : HasDerivAt (fun r : ℝ => p + (r * s) • e) (s • e) u := by
    simpa only [one_mul, id_eq] using
      (((hasDerivAt_id u).mul_const s).smul_const e).const_add p
  have hgline (u : ℝ) : HasDerivAt (fun r : ℝ => g (p + (r * s) • e))
      (s * d (p + (u * s) • e)) u := by
    simpa only [map_smul, smul_eq_mul, d, Function.comp_def] using
      ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u (hline u))
  have hdline (u : ℝ) : HasDerivAt (fun r : ℝ => d (p + (r * s) • e))
      (s * D (p + (u * s) • e)) u := by
    simpa only [map_smul, smul_eq_mul, D, d, Function.comp_def] using
      ((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u (hline u))
  have hprimitive (u : ℝ) : HasDerivAt
      (fun r : ℝ => g (p + (r * s) • e) + (1 - r) * s * d (p + (r * s) • e))
      (s ^ 2 * ((1 - u) * D (p + (u * s) • e))) u := by
    convert (hgline u).add
      ((((hasDerivAt_const u 1).sub (hasDerivAt_id u)).mul_const s).mul (hdline u)) using 1
    · funext r
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
    · simp only [Pi.sub_apply, id_eq]
      ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hprimitive u) (hi.const_mul (s ^ 2))
  rw [intervalIntegral.integral_const_mul] at he
  simpa only [one_mul, sub_self, zero_mul, zero_smul, add_zero, sub_zero,
    sub_add_eq_sub_sub] using he.symm

/-- O'Connell, Section 8: after removing the linear scalar term, bounded
second derivatives dominate the quotient by a Gaussian square. A continuous
killing weight in `[0,1]` and an almost surely convergent base point preserve
the half-diagonal limit. -/
theorem row_scalar_weighted_remainder_limit {A E : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (e z : E) (b : ℝ≥0 → A → E) (k : ℝ≥0 → A → ℝ)
    (hb : Continuous (Function.uncurry b)) (hk : Continuous (Function.uncurry k))
    (hk01 : ∀ t a, 0 ≤ k t a ∧ k t a ≤ 1) (hk0 : ∀ a, k 0 a = 1)
    (hb0 : ∀ᵐ a ∂μ, b 0 a = z) :
    let ν := μ.prod (gaussianReal 0 1)
    let F := fun (t : ℝ) (a : A × ℝ) => k t.toNNReal a.1 *
      (g (b t.toNNReal a.1 + (Real.sqrt t * a.2) • e) - g (b t.toNNReal a.1) -
        (Real.sqrt t * a.2) * fderiv ℝ g (b t.toNNReal a.1) e) / t
    (∀ t : ℝ, 0 < t → Integrable (F t) ν) ∧
      Tendsto (fun t : ℝ => ∫ a, F t a ∂ν) (𝓝[>] (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p e) z e)) := by
  intro ν F
  let D := fun p => fderiv ℝ (fun q => fderiv ℝ g q e) p e
  let T := fun q : E × ℝ => ∫ u : ℝ in 0..1, (1 - u) * D (q.1 + (u * q.2) • e)
  have hd : ContDiff ℝ ∞ (fun p => fderiv ℝ g p e) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hD : Continuous D :=
    ((hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hDc : HasCompactSupport D := (hgc.fderiv_apply ℝ e).fderiv_apply ℝ e
  obtain ⟨C, hC⟩ := hDc.exists_bound_of_continuous hD
  have hT : Continuous T := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (continuous_const.sub continuous_snd).mul
      (hD.comp (continuous_fst.fst.add
        ((continuous_snd.mul continuous_fst.snd).smul continuous_const)))
  have hTb (p : E) (s : ℝ) : ‖T (p, s)‖ ≤ C := by
    have hbound (u : ℝ) (hu : u ∈ Set.uIoc (0 : ℝ) 1) :
        ‖(1 - u) * D (p + (u * s) • e)‖ ≤ C := by
      rw [uIoc_of_le zero_le_one] at hu
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hu.1])).trans (hC _)
    simpa only [T, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hunit : (∫ u : ℝ in 0..1, 1 - u) = (1 / 2 : ℝ) := by
    have hi : IntervalIntegrable (fun u : ℝ => u) volume 0 1 := by
      exact (show Continuous (fun u : ℝ => u) by fun_prop).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hT0 : T (z, 0) = (1 / 2 : ℝ) * D z := by
    simp only [T, mul_zero, zero_smul, add_zero]
    rw [intervalIntegral.integral_mul_const, hunit]
  let G := fun (t : ℝ) (a : A × ℝ) =>
    k t.toNNReal a.1 * a.2 ^ 2 * T (b t.toNNReal a.1, Real.sqrt t * a.2)
  -- The Taylor identity cancels time against the squared Gaussian scaling.
  have hFG (t : ℝ) (ht : 0 < t) : F t = G t := by
    funext a
    rw [show F t a = k t.toNNReal a.1 *
      (g (b t.toNNReal a.1 + (Real.sqrt t * a.2) • e) - g (b t.toNNReal a.1) -
        (Real.sqrt t * a.2) * fderiv ℝ g (b t.toNNReal a.1) e) / t from rfl,
      (row_scalar_taylor_integral g hg (b t.toNNReal a.1) e (Real.sqrt t * a.2)).2]
    change k t.toNNReal a.1 * ((Real.sqrt t * a.2) ^ 2 *
      T (b t.toNNReal a.1, Real.sqrt t * a.2)) / t = _
    rw [mul_pow, Real.sq_sqrt ht.le]
    dsimp only [G]
    field_simp
  have hGm (t : ℝ) : AEStronglyMeasurable (G t) ν := by
    apply Continuous.aestronglyMeasurable
    exact (((hk.comp (continuous_const.prodMk continuous_fst)).mul
      (continuous_snd.pow 2)).mul (hT.comp
        ((hb.comp (continuous_const.prodMk continuous_fst)).prodMk
          (continuous_const.mul continuous_snd))))
  have hGb (t : ℝ) (a : A × ℝ) : ‖G t a‖ ≤ C * a.2 ^ 2 := by
    dsimp only [G]
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk01 _ _).1,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ 1 * a.2 ^ 2 * C := mul_le_mul
        (mul_le_mul_of_nonneg_right (hk01 _ _).2 (sq_nonneg _))
        (hTb _ _) (norm_nonneg _) (by positivity)
      _ = C * a.2 ^ 2 := by ring
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hbound : Integrable (fun a : A × ℝ => C * a.2 ^ 2) ν :=
    (hsq.comp_snd μ).const_mul C
  have hGi (t : ℝ) : Integrable (G t) ν :=
    hbound.mono' (hGm t) (ae_of_all _ (hGb t))
  have hlim : ∀ᵐ a : A × ℝ ∂ν, Tendsto (fun t : ℝ => G t a) (𝓝[>] 0)
      (𝓝 (a.2 ^ 2 * ((1 / 2 : ℝ) * D z))) := by
    have hz : ∀ᵐ a : A × ℝ ∂ν, b 0 a.1 = z :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := gaussianReal 0 1)).ae hb0
    filter_upwards [hz] with a ha
    have hb' : Tendsto (fun t : ℝ => b t.toNNReal a.1) (𝓝[>] 0) (𝓝 (b 0 a.1)) := by
      simpa only [Function.comp_def, Function.uncurry_def, Real.toNNReal_zero] using
        ((hb.comp (continuous_real_toNNReal.prodMk continuous_const)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hk' : Tendsto (fun t : ℝ => k t.toNNReal a.1) (𝓝[>] 0) (𝓝 (k 0 a.1)) := by
      simpa only [Function.comp_def, Function.uncurry_def, Real.toNNReal_zero] using
        ((hk.comp (continuous_real_toNNReal.prodMk continuous_const)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hs : Tendsto (fun t : ℝ => Real.sqrt t * a.2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero, zero_mul] using
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds |>.mul_const a.2
    have ht := hT.continuousAt.tendsto.comp (hb'.prodMk_nhds hs)
    simpa only [G, Real.toNNReal_zero, ha, hk0, hT0, one_mul, Function.comp_def] using
      (hk'.mul_const (a.2 ^ 2)).mul ht
  have hmoment : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun x : ℝ => x) (by fun_prop)] at hv
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv
  have hresult : (∫ a : A × ℝ, a.2 ^ 2 * ((1 / 2 : ℝ) * D z) ∂ν) =
      (1 / 2 : ℝ) * D z := by
    rw [integral_prod _ ((hsq.mul_const _).comp_snd μ)]
    simp only [integral_mul_const, hmoment, one_mul, integral_const, probReal_univ, one_smul]
  refine ⟨fun t ht => hFG t ht ▸ hGi t, ?_⟩
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun a : A × ℝ => C * a.2 ^ 2) (Eventually.of_forall hGm)
    (Eventually.of_forall fun t => ae_of_all _ (hGb t)) hbound hlim
  rw [hresult] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hFG t ht]

/-- O'Connell, Section 8: a time-`t` scalar Brownian marginal is a fixed
standard Gaussian multiplied by the square root of elapsed time. -/
theorem row_scalar_gaussian_scaling (t : ℝ≥0) :
    HasLaw (fun x : ℝ => Real.sqrt (t : ℝ) * x) (gaussianReal 0 t) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  have he : NNReal.mk (Real.sqrt (t : ℝ) ^ 2) (sq_nonneg _) = t := by
    apply NNReal.eq
    rw [NNReal.coe_mk]
    exact Real.sq_sqrt t.2
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (t : ℝ))
  simp only [mul_zero, mul_one] at h
  rw [he] at h
  exact h

/-- O'Connell, Section 8: the fresh independent scalar adds precisely its
half-diagonal second derivative. The linear term has zero integral under its
Gaussian marginal, and the remainder uses a single fixed product law. -/
theorem row_scalar_brownian_difference_limit {A E : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (e z : E) (b : ℝ≥0 → A → E) (k : ℝ≥0 → A → ℝ)
    (hb : Continuous (Function.uncurry b)) (hk : Continuous (Function.uncurry k))
    (hk01 : ∀ t a, 0 ≤ k t a ∧ k t a ≤ 1) (hk0 : ∀ a, k 0 a = 1)
    (hb0 : ∀ᵐ a ∂μ, b 0 a = z)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let I := fun (t : ℝ≥0) (a : A × C(ℝ≥0, ℝ)) =>
      k t a.1 * (g (b t a.1 + a.2 t • e) - g (b t a.1))
    (∀ t, Integrable (I t) (μ.prod W.toMeasure)) ∧
      Tendsto (fun t : ℝ => (∫ a, I t.toNNReal a ∂μ.prod W.toMeasure) / t)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p e) z e)) := by
  intro I
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hkbound (t : ℝ≥0) (a : A) : ‖k t a‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hk01 t a).1]
    exact (hk01 t a).2
  have hdiffbound (t : ℝ≥0) (a : A) (x : ℝ) :
      ‖k t a * (g (b t a + x • e) - g (b t a))‖ ≤ 2 * B := by
    rw [norm_mul]
    calc
      _ ≤ 1 * (B + B) := mul_le_mul (hkbound t a)
        ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _))) (norm_nonneg _) zero_le_one
      _ = 2 * B := by ring
  have hIi (t : ℝ≥0) : Integrable (I t) (μ.prod W.toMeasure) := by
    apply (integrable_const (2 * B)).mono'
    · apply Continuous.aestronglyMeasurable
      exact (hk.comp (continuous_const.prodMk continuous_fst)).mul
        ((hg.continuous.comp ((hb.comp (continuous_const.prodMk continuous_fst)).add
          ((continuous_eval_const t).comp continuous_snd |>.smul continuous_const))).sub
          (hg.continuous.comp (hb.comp (continuous_const.prodMk continuous_fst))))
    · exact ae_of_all _ fun a => hdiffbound t a.1 (a.2 t)
  let J := fun (t : ℝ≥0) (a : A × ℝ) =>
    k t a.1 * (g (b t a.1 + (Real.sqrt (t : ℝ) * a.2) • e) - g (b t a.1))
  have hJi (t : ℝ≥0) : Integrable (J t) (μ.prod (gaussianReal 0 1)) := by
    apply (integrable_const (2 * B)).mono'
    · apply Continuous.aestronglyMeasurable
      exact (hk.comp (continuous_const.prodMk continuous_fst)).mul
        ((hg.continuous.comp ((hb.comp (continuous_const.prodMk continuous_fst)).add
          ((continuous_const.mul continuous_snd).smul continuous_const))).sub
          (hg.continuous.comp (hb.comp (continuous_const.prodMk continuous_fst))))
    · exact ae_of_all _ fun a => hdiffbound t a.1 _
  have hIJ (t : ℝ≥0) : (∫ a, I t a ∂μ.prod W.toMeasure) =
      ∫ a, J t a ∂μ.prod (gaussianReal 0 1) := by
    rw [integral_prod _ (hIi t), integral_prod _ (hJi t)]
    apply integral_congr_ae
    apply ae_of_all
    intro a
    let φ := fun x : ℝ => k t a * (g (b t a + x • e) - g (b t a))
    have hm : AEStronglyMeasurable φ (gaussianReal 0 t) := by
      apply Continuous.aestronglyMeasurable
      exact continuous_const.mul ((hg.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const)
    have hw := (hW.toIsPreBrownianReal.hasLaw_eval t).integral_comp hm
    have hs := (row_scalar_gaussian_scaling t).integral_comp hm
    exact hw.trans hs.symm
  let ν := μ.prod (gaussianReal 0 1)
  let L := fun (t : ℝ≥0) (a : A × ℝ) =>
    (k t a.1 * fderiv ℝ g (b t a.1) e * Real.sqrt (t : ℝ)) * a.2
  have hd : ContDiff ℝ ∞ (fun p => fderiv ℝ g p e) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨B₁, hB₁⟩ := (hgc.fderiv_apply ℝ e).exists_bound_of_continuous hd.continuous
  have hcoeff (t : ℝ≥0) : Integrable
      (fun a : A => k t a * fderiv ℝ g (b t a) e * Real.sqrt (t : ℝ)) μ := by
    apply Integrable.mul_const _ (Real.sqrt (t : ℝ))
    apply (integrable_const B₁).mono'
    · exact ((hk.comp (continuous_const.prodMk continuous_id)).mul
        (hd.continuous.comp (hb.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    · apply ae_of_all
      intro a
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hkbound t a) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hB₁ (b t a))
  have hLi (t : ℝ≥0) : Integrable (L t) ν :=
    (hcoeff t).mul_prod ((memLp_id_gaussianReal 1).integrable (by simp))
  have hL0 (t : ℝ≥0) : (∫ a, L t a ∂ν) = 0 := by
    rw [integral_prod _ (hLi t)]
    simp only [L]
    simp_rw [integral_const_mul _ (fun y : ℝ => y), integral_id_gaussianReal, mul_zero]
    exact integral_zero _ _
  obtain ⟨_, hrem⟩ := row_scalar_weighted_remainder_limit μ g hg hgc e z b k hb hk hk01 hk0 hb0
  refine ⟨hIi, ?_⟩
  apply hrem.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hIJ]
  have hc : (fun a : A × ℝ => k t.toNNReal a.1 *
      (g (b t.toNNReal a.1 + (Real.sqrt t * a.2) • e) - g (b t.toNNReal a.1) -
        (Real.sqrt t * a.2) * fderiv ℝ g (b t.toNNReal a.1) e) / t) =
      fun a => (J t.toNNReal a - L t.toNNReal a) / t := by
    funext a
    dsimp only [J, L]
    rw [Real.coe_toNNReal t ht.le]
    ring
  rw [hc, integral_div, integral_sub (hJi _) (hLi _), hL0, sub_zero]

end PathLaws.Polymer.OCY
