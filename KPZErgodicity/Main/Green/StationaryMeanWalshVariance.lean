module

public import KPZErgodicity.Main.Green.StationaryMeanNormalizedWalsh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences

@[expose] public section

/-! # Short-time normalized Walsh variance

Source: `SHE`, `lm:stat`, lane B repair 1. Rescale the original causal
strip, use L12 continuity of the physical sections and initial-mass
Hölder, and pass the real squared integrals through the spatial envelope.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩

private theorem strip_fubini (f : ℝ × ℝ → ℝ) (b : ℝ)
    (hf : IntegrableOn f (Ioo 0 b ×ˢ (univ : Set ℝ))) :
    (∫ q in Ioo 0 b ×ˢ (univ : Set ℝ), f q) = ∫ s in Ioo 0 b, ∫ y, f (s, y) := by
  have he : (volume : Measure (ℝ × ℝ)).restrict (Ioo 0 b ×ˢ (univ : Set ℝ)) =
      (volume.restrict (Ioo 0 b)).prod (volume : Measure ℝ) := by
    change ((volume : Measure ℝ).prod volume).restrict _ = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  change Integrable f ((volume : Measure (ℝ × ℝ)).restrict _) at hf
  rw [he] at hf ⊢
  exact integral_prod _ hf

private theorem strip_snd_integrable (f : ℝ → ℝ) (hf : Integrable f) (b : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ => f q.2) (Ioo 0 b ×ˢ (univ : Set ℝ)) := by
  change Integrable _ (((volume : Measure ℝ).prod volume).restrict _)
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  simpa only [one_mul] using
    (integrableOn_const (C := (1 : ℝ)) (s := Ioo (0 : ℝ) b) measure_Ioo_lt_top.ne).mul_prod hf

private theorem strip_rescale (f : ℝ × ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hf : IntegrableOn f (Ioo 0 t ×ˢ (univ : Set ℝ)))
    (hscaled : IntegrableOn (fun q : ℝ × ℝ => f (t * q.1, q.2))
      (Ioo 0 1 ×ˢ (univ : Set ℝ))) :
    (∫ q in Ioo 0 t ×ˢ (univ : Set ℝ), f q) / t =
      ∫ q in Ioo 0 1 ×ˢ (univ : Set ℝ), f (t * q.1, q.2) := by
  rw [strip_fubini f t hf, strip_fubini _ 1 hscaled,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ s in 0..t, ∫ y, f (s, y)) / t =
    ∫ u in 0..1, (fun s : ℝ => ∫ y, f (s, y)) (t * u)
  have h := intervalIntegral.integral_comp_mul_left
    (a := 0) (b := 1) (fun s : ℝ => ∫ y, f (s, y)) ht.ne'
  simpa only [mul_zero, mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm] using h.symm

private theorem integral_sq_toLp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : MemLp f 2 μ) :
    (∫ p, f p ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  have he : (∫ p, ((hf.toLp f : Lp ℝ 2 μ) : α → ℝ) p ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
    simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, pow_two] using
      (real_inner_self_eq_norm_sq (hf.toLp f))
  exact (integral_congr_ae (hf.coeFn_toLp.fun_comp (fun x : ℝ => x ^ 2))).symm.trans he

private theorem toLp_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, MemLp (f n) p μ) (hg : MemLp g p μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine h.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hx hy
  exact (congrArg₂ (· - ·) hx hy).symm

private theorem normalized_sq_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (ξ : α → ℝ) (hξ : MemLp ξ 4 μ)
    (F : ℕ → Lp ℝ 4 μ) (G : Lp ℝ 4 μ) (hF : Tendsto F atTop (𝓝 G)) :
    Tendsto (fun n => ∫ p, (ξ p * F n p) ^ 2 ∂μ) atTop
      (𝓝 (∫ p, (ξ p * G p) ^ 2 ∂μ)) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv,
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul] <;> norm_num⟩
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (hξ.toLp ξ)
  have hM (f : Lp ℝ 4 μ) : (M f : α → ℝ) =ᵐ[μ] fun p => ξ p * f p := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hξ.toLp ξ) f,
      hξ.coeFn_toLp] with p hp hξp
    dsimp only [M]
    rw [ContinuousLinearMap.holderL_apply_apply, hp, ContinuousLinearMap.mul_apply', hξp]
  have ht := ((M.continuous.tendsto G).comp hF).norm.pow 2
  have he (f : Lp ℝ 4 μ) : (∫ p, (ξ p * f p) ^ 2 ∂μ) = ‖M f‖ ^ 2 := by
    have hmem : MemLp (fun p => ξ p * f p) 2 μ := hξ.fun_mul (Lp.memLp f)
    rw [integral_sq_toLp μ _ hmem]
    have heq : hmem.toLp (fun p => ξ p * f p) = M f :=
      Lp.ext (hmem.coeFn_toLp.trans (hM f).symm)
    rw [heq]
  simpa only [he, Function.comp_def] using ht

private theorem integral_sq_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal b) :
    MemLp f 2 μ ∧ (∫ p, f p ^ 2 ∂μ) ≤ b ^ 2 := by
  have hf : MemLp f 2 μ := h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf, ?_⟩
  rw [integral_sq_toLp μ f hf, Lp.norm_toLp]
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hb] at hr
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2

section Model

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
  (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
  (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
  (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
  (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
  (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
  (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
  (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))

local notation "μ₀" => P.prod BM
local notation "R" => (fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (Prod.snd p x))
local notation "K" => (fun (t : ℝ) (z : BrownianStartSample Ω × (ℝ × ℝ)) =>
  @dite ℝ (Membership.mem (Ioo (0 : ℝ) t) (Prod.fst (Prod.snd z)))
    (Classical.propDecidable _) (fun hs =>
    (∫ x, φ x * GreensCDRP.heat (t - Prod.fst (Prod.snd z)) (x - Prod.snd (Prod.snd z))) *
      brownianStartValue 0 (U (Prod.fst z)) (Prod.fst (Prod.snd z))
        (le_of_lt (And.left (Set.mem_Ioo.mp hs))) (Prod.snd (Prod.snd z))) (fun _ => 0))
local notation "g" => (fun (t : ℝ) (q : ℝ × ℝ) => ∫ p, (K t (p, q) / R p) ^ 2 ∂μ₀)
local notation "Vφ" => (fun p : BrownianStartSample Ω =>
  (∫ y, (φ y) ^ 2 * Real.exp (2 * Prod.snd p y)) / (R p) ^ 2)

include hW hZ hBM hUm hU hφpos ha hφ

omit hW hZ hBM hUm hU hφpos ha hφ [MeasurableSpace Ω] in
private theorem kernel_eq (t : ℝ) : K t =
    (fun z : BrownianStartSample Ω × (ℝ × ℝ) =>
      if hs : z.2.1 ∈ Ioo 0 t then
        (∫ x, φ x * GreensCDRP.heat (t - z.2.1) (x - z.2.2)) *
          brownianStartValue 0 (U z.1) z.2.1 hs.1.le z.2.2 else 0) := by
  funext z
  by_cases hs : z.2.1 ∈ Ioo 0 t
  · simp only [dite_eq_left hs]
  · simp only [dite_eq_right hs]

private theorem section_variance_tendsto (u y : ℝ) (hu : u ∈ Ioo 0 1) :
    Tendsto (fun t : ℝ => g t (t * u, y)) (𝓝[>] 0)
      (𝓝 (∫ p, (φ y * Real.exp (p.2 y) / R p) ^ 2 ∂μ₀)) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro v hv
  have hgood : ∀ᶠ n in atTop, v n ∈ Ioc (0 : ℝ) 1 :=
    hv.eventually (Ioc_mem_nhdsGT zero_lt_one)
  -- Replace finitely many times so every physical section lies in the compact window.
  let w := fun n => if v n ∈ Ioc (0 : ℝ) 1 then v n else 1
  have hw (n : ℕ) : w n ∈ Ioc (0 : ℝ) 1 := by
    dsimp only [w]
    split
    · assumption
    · norm_num
  have hweq : w =ᶠ[atTop] v := by
    filter_upwards [hgood] with n hn
    exact ite_eq_left hn
  have hw0 : Tendsto w atTop (𝓝 (0 : ℝ)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin hv).congr' hweq.symm
  let z : BrownianFuturePoint 0 := (⟨0, le_rfl⟩, y)
  let zn : ℕ → BrownianFuturePoint 0 :=
    fun n => (⟨w n * u, mul_nonneg (hw n).1.le hu.1.le⟩, y)
  have hzn : Tendsto zn atTop (𝓝 z) := by
    apply Tendsto.prodMk_nhds _ tendsto_const_nhds
    apply tendsto_subtype_rng.mpr
    simpa only [zero_mul] using hw0.mul_const u
  have hwindow (n : ℕ) : ((zn n).1 : ℝ) ≤ 1 :=
    (mul_le_of_le_one_right (hw n).1.le hu.2.le).trans (hw n).2
  let f := fun n (p : BrownianStartSample Ω) =>
    brownianStartValue 0 (U p) (zn n).1 (zn n).1.2 y
  let f₀ := fun p : BrownianStartSample Ω => brownianStartValue 0 (U p) 0 le_rfl y
  have h12 := stationary_brownian_start_section_tendsto_twelve
    P W hW Z hZ BM hBM U hUm hU 1 |y| z zn (by norm_num [z])
    hwindow (fun _ => le_rfl) hzn
  change (∀ n, MemLp (f n) 12 μ₀) ∧ MemLp f₀ 12 μ₀ ∧
    Tendsto (fun n => eLpNorm (fun p => f n p - f₀ p) 12 μ₀) atTop (𝓝 0) at h12
  have hf (n) : MemLp (f n) 4 μ₀ := (h12.1 n).mono_exponent (by norm_num)
  have hf₀ : MemLp f₀ 4 μ₀ := h12.2.1.mono_exponent (by norm_num)
  have h4 : Tendsto (fun n => eLpNorm (fun p => f n p - f₀ p) 4 μ₀) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12.2.2
      (fun _ => zero_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  let F := fun n => (hf n).toLp (f n)
  let G := hf₀.toLp f₀
  have hFG : Tendsto F atTop (𝓝 G) := toLp_tendsto μ₀ f f₀ hf hf₀ h4
  -- The heat pairing tends to the continuous test at the positive shrinking gap.
  let gap : ℕ → ℝ≥0 := fun n =>
    NNReal.mk (w n * (1 - u)) (mul_nonneg (hw n).1.le (sub_nonneg.mpr hu.2.le))
  have hgap0 : Tendsto gap atTop (𝓝 (0 : ℝ≥0)) := by
    apply NNReal.tendsto_coe.mp
    simpa only [gap, NNReal.coe_mk, NNReal.coe_zero, zero_mul] using hw0.mul_const (1 - u)
  have hgap : Tendsto gap atTop (𝓝[>] (0 : ℝ≥0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hgap0, Eventually.of_forall fun n =>
      mul_pos (hw n).1 (sub_pos.mpr hu.2)⟩
  let c := fun n => ∫ x, φ x * GreensCDRP.heat (gap n) (x - y)
  have hc : Tendsto c atTop (𝓝 (φ y)) :=
    (StationaryMean.tested_heat_tendsto_zero φ a A (by linarith only [ha]) hφ y).2.comp hgap
  have hInv := (StationaryMean.brownian_initial_tested_mass_inv_memLp_four
    P BM hBM φ hφpos a A (by linarith only [ha]) hφ).2
  -- The continuous Holder map multiplies L4 sections by the fixed reciprocal in L4.
  have ht := normalized_sq_tendsto μ₀ (fun p => (R p)⁻¹) hInv
    (fun n => c n • F n) (φ y • G) (hc.smul hFG)
  have hinitial : f₀ =ᵐ[μ₀] fun p => Real.exp (p.2 y) := by
    filter_upwards [hU] with p hp
    simpa only [f₀, brownianStartValue, sub_self, brownianTiltFamily,
      KPZInvariance.initialProfile, ContinuousMap.coe_mk, zero_mul, add_zero] using hp.1 y
  have he (n : ℕ) : (∫ p, ((R p)⁻¹ * (c n • F n) p) ^ 2 ∂μ₀) = g (w n) (w n * u, y) := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (c n) (F n),
      (show (F n : BrownianStartSample Ω → ℝ) =ᵐ[μ₀] f n from (hf n).coeFn_toLp)] with p hp hfp
    have hs : w n * u ∈ Ioo 0 (w n) :=
      ⟨mul_pos (hw n).1 hu.1, mul_lt_of_lt_one_right (hw n).1 hu.2⟩
    have hegap : w n - w n * u = (gap n : ℝ) := by
      change w n - w n * u = w n * (1 - u)
      ring
    simp only [hp, Pi.smul_apply, smul_eq_mul, hfp, dite_eq_left hs, hegap]
    dsimp only [c, f, zn]
    rw [div_eq_mul_inv]
    ring
  have he₀ : (∫ p, ((R p)⁻¹ * (φ y • G) p) ^ 2 ∂μ₀) =
      ∫ p, (φ y * Real.exp (p.2 y) / R p) ^ 2 ∂μ₀ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (φ y) G,
      (show (G : BrownianStartSample Ω → ℝ) =ᵐ[μ₀] f₀ from hf₀.coeFn_toLp),
      hinitial] with p hp hfp hip
    simp only [hp, Pi.smul_apply, smul_eq_mul, hfp, hip, div_eq_mul_inv]
    ring
  rw [he₀] at ht
  have ht' := ht.congr he
  exact ht'.congr' (hweq.fun_comp (fun s : ℝ => g s (s * u, y)))

private theorem variance_envelope : ∃ C : ℝ, 0 < C ∧
    (∀ t : ℝ, Measurable (g t)) ∧
    (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ q : ℝ × ℝ,
      Integrable (fun p => (K t (p, q) / R p) ^ 2) μ₀ ∧
      g t q ≤ C * Real.exp (-(2 * (a - 6)) * |q.2|)) ∧
    (∀ (t : ℝ), 0 < t → t ≤ 1 →
      IntegrableOn (g t) (Ioo 0 t ×ˢ (univ : Set ℝ)) ∧
      IntegrableOn (fun q : ℝ × ℝ => g t (t * q.1, q.2))
        (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  obtain ⟨_, D, hD, henv⟩ := stationary_brownian_start_normalized_walsh_memLp
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ
  have hRm : Measurable R :=
    ((φ.continuous.measurable.comp measurable_snd).mul
      continuous_eval.measurable.exp).stronglyMeasurable.integral_prod_right'.measurable.comp
        measurable_snd
  have hm (t : ℝ) : Measurable (g t) := by
    have hK := (StationaryMean.measurable_tested_walsh_integrand
      U hUm φ a A (by linarith only [ha]) hφ t).2
    simpa only [Function.comp_def, Pi.div_apply] using
      (((hK.div (hRm.comp measurable_fst)).pow_const 2).stronglyMeasurable.integral_prod_left'
        (μ := μ₀)).measurable
  have hb (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (q : ℝ × ℝ) :
      Integrable (fun p => (K t (p, q) / R p) ^ 2) μ₀ ∧
      g t q ≤ D ^ 2 * Real.exp (-(2 * (a - 6)) * |q.2|) := by
    by_cases hs : q.1 ∈ Ioo 0 t
    · have hn : eLpNorm (fun p => (R p)⁻¹ * K t (p, q)) 2 μ₀ ≤
          (Ioo 0 t).indicator
            (fun _ => ENNReal.ofReal (D * Real.exp (-(a - 6) * |q.2|))) q.1 := by
        rw [kernel_eq U φ t]
        exact (henv t ht ht1).2.1 q
      have hn' : eLpNorm (fun p => K t (p, q) / R p) 2 μ₀ ≤
          ENNReal.ofReal (D * Real.exp (-(a - 6) * |q.2|)) := by
        have he := eLpNorm_congr_ae (p := 2) (ae_of_all μ₀ fun p =>
          show K t (p, q) / R p = (R p)⁻¹ * K t (p, q) by rw [div_eq_mul_inv, mul_comm])
        exact he.le.trans (hn.trans_eq (Set.indicator_of_mem hs _))
      obtain ⟨hmem, hsq⟩ := integral_sq_bound μ₀ _ _ (mul_nonneg hD.le (Real.exp_nonneg _)) hn'
      refine ⟨hmem.integrable_sq, ?_⟩
      refine hsq.trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    · dsimp only
      simp only [dite_eq_right hs, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨integrable_zero _ _ _, by positivity⟩
  have hi : Integrable (fun y : ℝ => D ^ 2 * Real.exp (-(2 * (a - 6)) * |y|)) :=
    (StationaryMean.integrable_exp_neg_mul_abs (by linarith only [ha])).const_mul _
  refine ⟨D ^ 2, sq_pos_of_pos hD, hm, hb, ?_⟩
  intro t ht ht1
  constructor
  · apply (strip_snd_integrable _ hi t).mono' (hm t).aestronglyMeasurable.restrict
    exact ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact (hb t ht ht1 q).2
  · have hscaled : Measurable (fun q : ℝ × ℝ => g t (t * q.1, q.2)) :=
      (hm t).comp (by fun_prop)
    apply (strip_snd_integrable _ hi 1).mono' hscaled.aestronglyMeasurable.restrict
    exact ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact (hb t ht ht1 (t * q.1, q.2)).2

omit hW hZ hUm hU in
private theorem initial_variance_fubini :
    (∀ᵐ p ∂μ₀, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧ 0 < R p ∧
      Integrable (fun y => (φ y) ^ 2 * Real.exp (2 * p.2 y))) ∧ Integrable Vφ μ₀ ∧
    Integrable (fun z : BrownianStartSample Ω × ℝ =>
      (φ z.2 * Real.exp (z.1.2 z.2) / R z.1) ^ 2) ((μ₀).prod volume) ∧
    (∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∫ p,
      (φ q.2 * Real.exp (p.2 q.2) / R p) ^ 2 ∂μ₀) = ∫ p, Vφ p ∂μ₀ := by
  obtain ⟨hdom, hV⟩ := StationaryMean.brownian_initial_tested_variance_integrable
    P BM hBM φ hφpos a A ha hφ
  let F := fun z : BrownianStartSample Ω × ℝ =>
    (φ z.2 * Real.exp (z.1.2 z.2) / R z.1) ^ 2
  have hform (p : BrownianStartSample Ω) : (∫ y, F (p, y)) = Vφ p := by
    simp only [F, div_pow, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    exact integral_div _ _
  have hRm : Measurable R :=
    ((φ.continuous.measurable.comp measurable_snd).mul
      continuous_eval.measurable.exp).stronglyMeasurable.integral_prod_right'.measurable.comp
        measurable_snd
  have hFm : Measurable F :=
    (((φ.continuous.measurable.comp measurable_snd).mul
      (continuous_eval.measurable.comp (show Measurable
        (fun z : BrownianStartSample Ω × ℝ => (z.1.2, z.2)) from by fun_prop)).exp).div
          (hRm.comp measurable_fst)).pow_const 2
  -- Reuse the retained initial variance integrability to justify this Fubini passage.
  have hprod : Integrable F ((μ₀).prod volume) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hdom] with p hp
      apply (hp.2.2.div_const ((R p) ^ 2)).congr
      apply ae_of_all
      intro y
      dsimp only [F]
      rw [div_pow, mul_pow, ← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
    · simpa only [F, Real.norm_of_nonneg (sq_nonneg _), ← hform] using hV
  have hy : Integrable (fun y : ℝ => ∫ p, F (p, y) ∂μ₀) := hprod.integral_prod_right
  refine ⟨hdom, hV, hprod, ?_⟩
  rw [strip_fubini _ 1 (strip_snd_integrable _ hy 1)]
  simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_mul]
  exact (integral_integral_swap hprod).symm.trans (integral_congr_ae (ae_of_all _ hform))

/-- The original causal tested variance, divided by time, converges to the
expected initial variance coefficient. The unit-strip form and its exact
Jacobian identity are retained; `SHE`, `lm:stat`, lane B repair 1. -/
theorem stationary_brownian_start_tested_variance_integral_tendsto :
    (∀ᵐ p ∂μ₀, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧ 0 < R p ∧
      Integrable (fun y => (φ y) ^ 2 * Real.exp (2 * p.2 y))) ∧ Integrable Vφ μ₀ ∧
    (∀ (t : ℝ), 0 < t → t ≤ 1 →
      (∀ s y : ℝ, s ∈ Ioo 0 t →
        Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
      (∀ q : ℝ × ℝ, Integrable (fun p => (K t (p, q) / R p) ^ 2) μ₀) ∧
      IntegrableOn (g t) (Ioo 0 t ×ˢ (univ : Set ℝ)) ∧
      IntegrableOn (fun q : ℝ × ℝ => g t (t * q.1, q.2)) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      (∫ q in Ioo 0 t ×ˢ (univ : Set ℝ), g t q) / t =
        ∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g t (t * q.1, q.2)) ∧
    Tendsto (fun t : ℝ => ∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g t (t * q.1, q.2))
      (𝓝[>] 0) (𝓝 (∫ p, Vφ p ∂μ₀)) ∧
    Tendsto (fun t : ℝ => if 0 < t ∧ t ≤ 1 then
      (∫ q in Ioo 0 t ×ˢ (univ : Set ℝ), g t q) / t else 0)
      (𝓝[>] 0) (𝓝 (∫ p, Vφ p ∂μ₀)) := by
  obtain ⟨C, _, hm, hb, hi⟩ := variance_envelope P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ
  obtain ⟨hdom, hV, _, hinitial⟩ := initial_variance_fubini P BM hBM φ hφpos a A ha hφ
  have hmajorant : IntegrableOn (fun q : ℝ × ℝ =>
      C * Real.exp (-(2 * (a - 6)) * |q.2|)) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    strip_snd_integrable _
      ((StationaryMean.integrable_exp_neg_mul_abs (by linarith only [ha])).const_mul C) 1
  -- Dominated convergence acts on real sample expectations on the fixed strip.
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (F := fun (t : ℝ) (q : ℝ × ℝ) => g t (t * q.1, q.2))
    (f := fun q : ℝ × ℝ => ∫ p, (φ q.2 * Real.exp (p.2 q.2) / R p) ^ 2 ∂μ₀)
    (l := 𝓝[>] (0 : ℝ)) (fun q : ℝ × ℝ => C * Real.exp (-(2 * (a - 6)) * |q.2|))
    (Eventually.of_forall fun t => ((hm t).comp (show Measurable
      (fun q : ℝ × ℝ => (t * q.1, q.2)) from by fun_prop)).aestronglyMeasurable.restrict)
    (by
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
      exact ae_of_all _ fun q => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        exact (hb t ht.1 ht.2 (t * q.1, q.2)).2)
    hmajorant (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
      exact section_variance_tendsto P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ q.1 q.2 hq.1)
  rw [hinitial] at hlim
  refine ⟨hdom, hV, ?_, hlim, ?_⟩
  · intro t ht ht1
    exact ⟨fun s y hs => StationaryMean.integrable_tested_heat_kernel φ a A
      (by linarith only [ha]) hφ (t - s) y (sub_pos.mpr hs.2),
      fun q => (hb t ht ht1 q).1, (hi t ht ht1).1, (hi t ht ht1).2,
      strip_rescale (g t) t ht (hi t ht ht1).1 (hi t ht ht1).2⟩
  · refine hlim.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    have ht' : 0 < t ∧ t ≤ 1 := ht
    rw [ite_eq_left ht']
    exact (strip_rescale (g t) t ht.1 (hi t ht.1 ht.2).1 (hi t ht.1 ht.2).2).symm

/-- Every family of exact tested witnesses for the common original Walsh
map has the normalized short-time variance limit on `P.prod BM`;
`SHE`, `lm:stat`, lane B repair 1. Witness agreement is needed only for
`0 < t ≤ 1`; the zero branch merely extends the scalar variance for the filter. -/
theorem stationary_brownian_start_normalized_walsh_variance_tendsto :
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ₀ (fun h p => W h p.1) X₀ 0
    ∀ (J : GreensCDRP.walshDomain μ₀ 0 G →ₗᵢ[ℝ] Lp ℝ 2 μ₀),
      GreensCDRP.IsWalshIntegral μ₀ (fun h p => W h p.1) 0 G J →
      ∀ (X : ℝ → GreensCDRP.walshDomain μ₀ 0 G),
        (∀ t : ℝ, 0 < t → t ≤ 1 →
          ((X t : Lp ℝ 2 ((μ₀).prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
            =ᵐ[(μ₀).prod volume] K t) →
        (∀ᵐ p ∂μ₀, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧ 0 < R p ∧
          Integrable (fun y => (φ y) ^ 2 * Real.exp (2 * p.2 y))) ∧ Integrable Vφ μ₀ ∧
        (∀ t : ℝ, 0 < t → t ≤ 1 →
          Integrable (fun p => ((J (X t) : BrownianStartSample Ω → ℝ) p / R p) ^ 2) μ₀) ∧
        Tendsto (fun t : ℝ => if 0 < t ∧ t ≤ 1 then
          (∫ p, ((J (X t) : BrownianStartSample Ω → ℝ) p / R p) ^ 2 ∂μ₀) / t else 0)
          (𝓝[>] 0) (𝓝 (∫ p, Vφ p ∂μ₀)) := by
  intro X₀ G J hJ X hX
  obtain ⟨hdom, hV, _, _, hlim⟩ := stationary_brownian_start_tested_variance_integral_tendsto
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ
  have htime (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      Integrable (fun p => ((J (X t) : BrownianStartSample Ω → ℝ) p / R p) ^ 2) μ₀ ∧
      (∫ p, ((J (X t) : BrownianStartSample Ω → ℝ) p / R p) ^ 2 ∂μ₀) =
        ∫ q in Ioo 0 t ×ˢ (univ : Set ℝ), g t q := by
    obtain ⟨_, _, hnorm⟩ := stationary_brownian_start_normalized_walsh_moments
      P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ J hJ t ht ht1
    have hXt := hX t ht ht1
    rw [kernel_eq U φ t] at hXt
    obtain ⟨_, _, _, _, _, hsq, _, _, _, hiso⟩ := hnorm (X t) hXt
    rw [← kernel_eq U φ t] at hiso
    exact ⟨hsq, hiso⟩
  refine ⟨hdom, hV, fun t ht ht1 => (htime t ht ht1).1, hlim.congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  have ht' : 0 < t ∧ t ≤ 1 := ht
  rw [ite_eq_left ht', ite_eq_left ht', (htime t ht.1 ht.2).2]

end Model

end KPZErgodicity
