module

public import KPZErgodicity.Main.Green.StationaryMeanWalshMesh
public import KPZErgodicity.Main.Green.StationaryMeanDriftMoments
public import GreensCDRP.Walsh.PullOut
public import GreensCDRP.Walsh.MeanZeroDeterministic

@[expose] public section

/-! # Normalization of the stationary tested Walsh integral

Source: `SHE`, `lm:stat`, lane B repair 1. The initial tested mass is
measurable at time zero. Its reciprocal can therefore be pulled through
the original Walsh map after section Hölder and Tonelli establish L².
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity

/-- The reciprocal tested initial mass is measurable in the original
initial filtration; `SHE`, `lm:stat`, lane B repair 1. -/
theorem stationary_brownian_start_initial_mass_inv_measurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration (P.prod BM) (fun h p => W h p.1) X₀ 0
    (∀ᵐ p : BrownianStartSample Ω ∂P.prod BM,
      Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
        0 < ∫ x, φ x * Real.exp (p.2 x)) ∧
    Measurable[G 0 le_rfl]
      (fun p : BrownianStartSample Ω => (∫ x, φ x * Real.exp (p.2 x))⁻¹) := by
  intro X₀ G
  refine ⟨(StationaryMean.brownian_initial_tested_mass_inverse_moment
    P BM hBM φ hφpos a A ha hφ 4 (by norm_num)).1, ?_⟩
  -- Integrate continuous evaluation on the continuous initial-profile carrier.
  have hF : Measurable (fun f : C(ℝ, ℝ) => ∫ x, φ x * f x) :=
    ((φ.continuous.measurable.comp measurable_snd).mul
      continuous_eval.measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable[G 0 le_rfl]
      (fun p => (∫ x, φ x * X₀ p x)⁻¹) :=
    measurable_inv.comp (hF.comp
      (stationary_brownian_start_initial_filtration P W hW BM).2.1)
  simpa only [X₀, KPZInvariance.initialProfile,
    ContinuousMap.coe_mk, zero_mul, add_zero] using hm

/-- The reciprocal initial tested mass has a fourth moment, with positivity
and spatial integrability retained; `SHE`, `lm:stat`, lane B repair 1. -/
theorem StationaryMean.brownian_initial_tested_mass_inv_memLp_four
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    (∀ᵐ p : BrownianStartSample Ω ∂P.prod BM,
      Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
        0 < ∫ x, φ x * Real.exp (p.2 x)) ∧
    MemLp (fun p : BrownianStartSample Ω =>
      (∫ x, φ x * Real.exp (p.2 x))⁻¹) 4 (P.prod BM) := by
  obtain ⟨hpos, hi⟩ := brownian_initial_tested_mass_inverse_moment
    P BM hBM φ hφpos a A ha hφ 4 (by norm_num)
  have hm : Measurable (fun p : BrownianStartSample Ω =>
      (∫ x, φ x * Real.exp (p.2 x))⁻¹) :=
    (((φ.continuous.measurable.comp measurable_snd).mul
      continuous_eval.measurable.exp).stronglyMeasurable.integral_prod_right'.measurable.comp
        measurable_snd).inv
  refine ⟨hpos, (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)).mp ?_⟩
  -- Positivity identifies the real negative power with the fourth power of the inverse.
  apply hi.congr
  filter_upwards [hpos] with p hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_neg_eq_inv_rpow,
    show (4 : ℝ) = (4 : ℕ) from rfl, Real.rpow_natCast, norm_inv,
    Real.norm_of_nonneg hp.2.le, inv_pow]

/-- The exact tested causal representative is jointly measurable; `SHE`,
`lm:stat`, lane B repair 1. Exponential decay retains heat integrability. -/
theorem StationaryMean.measurable_tested_walsh_integrand
    {Ω : Type*} [MeasurableSpace Ω]
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (t : ℝ) :
    (∀ s y : ℝ, s ∈ Ioo 0 t →
      Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
    Measurable (fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
      if hs : q.2.1 ∈ Ioo 0 t then
        (∫ x, φ x * GreensCDRP.heat (t - q.2.1) (x - q.2.2)) *
          brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0) := by
  classical
  refine ⟨fun s y hs => integrable_tested_heat_kernel
    φ a A ha hφ (t - s) y (sub_pos.mpr hs.2), ?_⟩
  let E := {q : BrownianStartSample Ω × (ℝ × ℝ) | q.2.1 ∈ Ioo 0 t}
  let : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hheat : Measurable (fun v : (ℝ × ℝ) × ℝ =>
      φ v.2 * GreensCDRP.heat (t - v.1.1) (v.2 - v.1.2)) :=
    (φ.continuous.measurable.comp measurable_snd).mul
      (GreensCDRP.measurable_heat.comp (show Measurable
        (fun v : (ℝ × ℝ) × ℝ => (t - v.1.1, v.2 - v.1.2)) from by fun_prop))
  have htrue : Measurable (fun q : E =>
      (∫ x, φ x * GreensCDRP.heat (t - q.1.2.1) (x - q.1.2.2)) *
        brownianStartValue 0 (U q.1.1) q.1.2.1 q.2.1.le q.1.2.2) := by
    have hp := (hheat.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable.comp
      (show Measurable (fun q : E => q.1.2) from by fun_prop)
    have hu : Measurable (fun q : E => (U q.1.1).1) :=
      measurable_subtype_coe.comp (hUm.comp (by fun_prop))
    exact hp.mul (continuous_eval.measurable.comp (hu.prodMk
      (show Measurable (fun q : E =>
        ((⟨q.1.2.1 - 0, sub_nonneg.mpr q.2.1.le⟩ : Ici (0 : ℝ)), q.1.2.2)) from
          by fun_prop)))
  exact Measurable.dite htrue measurable_const (measurableSet_Ioo.preimage (by fun_prop))

private theorem section_sq_identity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ) (hf : Measurable f) :
    eLpNorm f 2 (μ.prod ν) ^ 2 = ∫⁻ y, eLpNorm (fun p => f (p, y)) 2 μ ^ 2 ∂ν := by
  have hp (g : α × β → ℝ) (hg : Measurable g) :
      eLpNorm g 2 (μ.prod ν) ^ 2 = ∫⁻ q, ‖g q‖ₑ ^ 2 ∂μ.prod ν := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
        hg.aestronglyMeasurable
  rw [hp f hf, lintegral_prod_symm' _ (hf.enorm.pow_const 2)]
  apply lintegral_congr
  intro y
  symm
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat,
    Function.comp_def] using
    eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (hf.comp measurable_prodMk_right).aestronglyMeasurable

/-- Section Hölder bounds the normalized exact representative by an
exponentially decaying envelope. Tonelli gives product L² for each original
Walsh witness; `SHE`, `lm:stat`, lane B repair 1. -/
theorem stationary_brownian_start_normalized_walsh_memLp
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
    (∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧ 0 < R p) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (_ht : 0 < t) (_ht1 : t ≤ 1),
      let K := fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
        if hs : q.2.1 ∈ Ioo 0 t then
          (∫ x, φ x * GreensCDRP.heat (t - q.2.1) (x - q.2.2)) *
            brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0
      (∀ s y : ℝ, s ∈ Ioo 0 t →
        Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
      (∀ q : ℝ × ℝ, eLpNorm (fun p => (R p)⁻¹ * K (p, q)) 2 μ ≤
        (Ioo 0 t).indicator
          (fun _ => ENNReal.ofReal (C * Real.exp (-(a - 6) * |q.2|))) q.1) ∧
      ∀ X : Lp ℝ 2 (μ.prod volume),
        (X : BrownianStartSample Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume] K →
        MemLp (fun q => (R q.1)⁻¹ * K q) 2 (μ.prod volume) ∧
        MemLp (fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
          (R q.1)⁻¹ * (X : BrownianStartSample Ω × (ℝ × ℝ) → ℝ) q) 2
            (μ.prod volume) := by
  intro μ R
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv,
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul] <;> norm_num⟩
  obtain ⟨D, hD, _, henv⟩ :=
    stationary_brownian_start_tested_walsh_envelope φ hφpos a A ha hφ
  obtain ⟨hpos, hInv⟩ := StationaryMean.brownian_initial_tested_mass_inv_memLp_four
    P BM hBM φ hφpos a A (by linarith only [ha]) hφ
  let N := eLpNorm (fun p => (R p)⁻¹) 4 μ
  have hN : N ≠ ∞ := hInv.eLpNorm_ne_top
  let C := (1 + N.toReal) * D
  have hC : 0 < C := mul_pos (by positivity) hD
  have hNC : N * ENNReal.ofReal D ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD.le)
  refine ⟨hpos, C, hC, ?_⟩
  intro t ht ht1 K
  have he := henv Ω P W hW Z hZ BM hBM U hUm hU t ht ht1
  have hK := (StationaryMean.measurable_tested_walsh_integrand
    U hUm φ a A (by linarith only [ha]) hφ t).2
  have hRm : Measurable (fun p : BrownianStartSample Ω => (R p)⁻¹) :=
    (stationary_brownian_start_initial_mass_inv_measurable P W hW BM hBM
      φ hφpos a A (by linarith only [ha]) hφ).2.mono
      ((stationary_brownian_start_initial_filtration P W hW BM).2.2.1 0 le_rfl) le_rfl
  have hweighted : Measurable (fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
      (R q.1)⁻¹ * K q) := (hRm.comp measurable_fst).mul hK
  -- Hölder uses L4 for the inverse and the monotone L4 consequence of L12 for K.
  have hholder (q : ℝ × ℝ) :
      eLpNorm (fun p => (R p)⁻¹ * K (p, q)) 2 μ ≤
        N * eLpNorm (fun p => K (p, q)) 12 μ := by
    have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos
      (μ := μ) (p := 4) (q := 4) (r := 2)
      (φ := fun p => (R p)⁻¹) (f := fun p => K (p, q)) (by norm_num)
    exact hh.trans (mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_of_exponent_le
      (by norm_num : (4 : ℝ≥0∞) ≤ 12)))
  refine ⟨he.1, fun q => ?_, ?_⟩
  · by_cases hs : q.1 ∈ Ioo 0 t
    · have hb := (hholder q).trans (mul_le_mul' le_rfl (he.2.1 q))
      simp only [Set.indicator_of_mem hs] at hb ⊢
      refine hb.trans ?_
      rw [ENNReal.ofReal_mul hD.le, ← mul_assoc,
        ENNReal.ofReal_mul hC.le]
      exact mul_le_mul' hNC le_rfl
    · simp only [Set.indicator_of_notMem hs]
      simp only [K, dite_eq_right hs, mul_zero, eLpNorm_fun_zero, le_refl]
  · intro X hX
    -- Tonelli integrates the squared section estimate against the accepted mixed bound.
    have hfin : (∫⁻ q : ℝ × ℝ, eLpNorm (fun p => K (p, q)) 12 μ ^ 2) ≠ ∞ := by
      rw [← GreensCDRP.walshMNormSq_congr_ae μ 12 X K hX]
      exact ne_of_lt ((he.2.2.1 X hX).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
    have hsq : eLpNorm (fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
        (R q.1)⁻¹ * K q) 2 (μ.prod volume) ^ 2 < ∞ := by
      rw [section_sq_identity μ volume _ hweighted]
      calc
        _ ≤ ∫⁻ q : ℝ × ℝ, (N * eLpNorm (fun p => K (p, q)) 12 μ) ^ 2 :=
          lintegral_mono fun q => pow_le_pow_left' (hholder q) 2
        _ = N ^ 2 * ∫⁻ q : ℝ × ℝ, eLpNorm (fun p => K (p, q)) 12 μ ^ 2 := by
          simp_rw [mul_pow]
          exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top hN)
        _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hN))
          (lt_top_iff_ne_top.mpr hfin)
    have hm : MemLp (fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
        (R q.1)⁻¹ * K q) 2 (μ.prod volume) := by
      change eLpNorm _ 2 (μ.prod volume) < ∞
      by_contra hn
      have heq := top_unique (not_lt.mp hn)
      rw [heq, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
      exact (lt_irrefl ∞) hsq
    refine ⟨hm, hm.ae_eq ?_⟩
    filter_upwards [hX] with q hq
    rw [hq]

private theorem integral_sq_eq_norm_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Lp ℝ 2 μ) : (∫ p, (f p) ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, pow_two] using
    (real_inner_self_eq_norm_sq f)

private theorem integral_isometry_sq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (S : Submodule ℝ (Lp ℝ 2 ν))
    (J : S →ₗᵢ[ℝ] Lp ℝ 2 μ) (X : S) :
    (∫ p, ((J X : α → ℝ) p) ^ 2 ∂μ) =
      ∫ q, (((X : Lp ℝ 2 ν) : β → ℝ) q) ^ 2 ∂ν := by
  rw [integral_sq_eq_norm_sq μ (J X), integral_sq_eq_norm_sq ν (X : Lp ℝ 2 ν)]
  exact congrArg (fun x : ℝ => x ^ 2) (J.norm_map X)

/-- Pulling the initial reciprocal through the original Walsh map gives
an integrable centered normalized term and its real squared isometry;
`SHE`, `lm:stat`, lane B repair 1. This applies to every exact tested witness.
The time-space integral is ordinary product Lebesgue measure on the strip. -/
theorem stationary_brownian_start_normalized_walsh_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
    ∀ J : GreensCDRP.walshDomain μ 0 G →ₗᵢ[ℝ] Lp ℝ 2 μ,
      GreensCDRP.IsWalshIntegral μ (fun h p => W h p.1) 0 G J →
      ∀ (t : ℝ) (_ht : 0 < t) (_ht1 : t ≤ 1),
        let K := fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
          if hs : q.2.1 ∈ Ioo 0 t then
            (∫ x, φ x * GreensCDRP.heat (t - q.2.1) (x - q.2.2)) *
              brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0
        (∀ s y : ℝ, s ∈ Ioo 0 t →
          Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
        (∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧ 0 < R p) ∧
        ∀ X : GreensCDRP.walshDomain μ 0 G,
          ((X : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
            =ᵐ[μ.prod volume] K →
          ∃ X' : GreensCDRP.walshDomain μ 0 G,
            ((X' : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
              =ᵐ[μ.prod volume] (fun q => K q / R q.1) ∧
            (J X' : BrownianStartSample Ω → ℝ) =ᵐ[μ]
              (fun p => (J X : BrownianStartSample Ω → ℝ) p / R p) ∧
            Integrable (fun p => (J X : BrownianStartSample Ω → ℝ) p / R p) μ ∧
            (∫ p, (J X : BrownianStartSample Ω → ℝ) p / R p ∂μ) = 0 ∧
            Integrable (fun p => ((J X : BrownianStartSample Ω → ℝ) p / R p) ^ 2) μ ∧
            Integrable (fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
              (K q / R q.1) ^ 2) (μ.prod volume) ∧
            (∀ᵐ q : ℝ × ℝ ∂volume, Integrable (fun p => (K (p, q) / R p) ^ 2) μ) ∧
            Integrable (fun q : ℝ × ℝ => ∫ p, (K (p, q) / R p) ^ 2 ∂μ) volume ∧
            (∫ p, ((J X : BrownianStartSample Ω → ℝ) p / R p) ^ 2 ∂μ) =
              ∫ q in Ioo 0 t ×ˢ (univ : Set ℝ), ∫ p, (K (p, q) / R p) ^ 2 ∂μ := by
  intro μ R X₀ G J hJ t ht ht1 K
  have hG := (stationary_brownian_start_initial_filtration P W hW BM).2.2
  have hw := GreensCDRP.isWhiteNoise_comp_measurePreserving
    (measurePreserving_fst (μ := P) (ν := BM)) hW
  obtain ⟨_, _, _, hmem⟩ := stationary_brownian_start_normalized_walsh_memLp
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ
  have hpos := (StationaryMean.brownian_initial_tested_mass_inv_memLp_four
    P BM hBM φ hφpos a A (by linarith only [ha]) hφ).1
  refine ⟨fun s y hs => StationaryMean.integrable_tested_heat_kernel
    φ a A (by linarith only [ha]) hφ (t - s) y (sub_pos.mpr hs.2), hpos, ?_⟩
  intro X hX
  have hm := (hmem t ht ht1).2.2 (X : Lp ℝ 2 (μ.prod volume)) hX
  -- The pull-out theorem uses precisely the initial sigma field and the original J.
  obtain ⟨X', hX', hJX'⟩ := GreensCDRP.exists_walshDomain_mul_of_measurable μ
    (fun h p => W h p.1) 0 G hG J hJ (fun p => (R p)⁻¹)
    (stationary_brownian_start_initial_mass_inv_measurable P W hW BM hBM
      φ hφpos a A (by linarith only [ha]) hφ).2 X hm.2
  have hrep : ((X' : Lp ℝ 2 (μ.prod volume)) :
      BrownianStartSample Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume]
        (fun q => K q / R q.1) := by
    filter_upwards [hX', hX] with q hq hqX
    rw [hq, hqX, div_eq_mul_inv, mul_comm]
  have hpull : (J X' : BrownianStartSample Ω → ℝ) =ᵐ[μ]
      (fun p => (J X : BrownianStartSample Ω → ℝ) p / R p) := by
    filter_upwards [hJX'] with p hp
    rw [hp, div_eq_mul_inv, mul_comm]
  have hzero := GreensCDRP.integrable_and_integral_walsh_eq_zero
    μ (fun h p => W h p.1) hw 0 G hG J hJ X'
  have hsq : Integrable (fun p => ((J X : BrownianStartSample Ω → ℝ) p / R p) ^ 2) μ :=
    (Lp.memLp (J X')).integrable_sq.congr (hpull.fun_comp (fun x : ℝ => x ^ 2))
  have hproduct : Integrable (fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
      (K q / R q.1) ^ 2) (μ.prod volume) :=
    (Lp.memLp (X' : Lp ℝ 2 (μ.prod volume))).integrable_sq.congr
      (hrep.fun_comp (fun x : ℝ => x ^ 2))
  have houter : Integrable (fun q : ℝ × ℝ => ∫ p, (K (p, q) / R p) ^ 2 ∂μ) volume :=
    hproduct.integral_prod_right
  refine ⟨X', hrep, hpull, hzero.1.congr hpull,
    (integral_congr_ae hpull).symm.trans hzero.2, hsq, hproduct,
    hproduct.prod_left_ae, houter, ?_⟩
  -- Use the isometry in real form, then Fubini and the exact causal support.
  have hiso := integral_isometry_sq μ (μ.prod (volume : Measure (ℝ × ℝ)))
    (GreensCDRP.walshDomain μ 0 G) J X'
  have hstrip : (∫ q in Ioo 0 t ×ˢ (univ : Set ℝ), ∫ p, (K (p, q) / R p) ^ 2 ∂μ) =
      ∫ q : ℝ × ℝ, ∫ p, (K (p, q) / R p) ^ 2 ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
      have hs : q.1 ∉ Ioo 0 t := fun hs => hq ⟨hs, mem_univ _⟩
      simp only [K, dite_eq_right hs, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0),
        integral_zero]
  exact (integral_congr_ae (hpull.fun_comp (fun x : ℝ => x ^ 2)).symm).trans
    (hiso.trans ((integral_congr_ae (hrep.fun_comp (fun x : ℝ => x ^ 2))).trans
      ((integral_prod_symm _ hproduct).trans hstrip.symm)))

/-- The accepted tested-mass expansion supplies a common original Walsh map
and normalized witnesses with centered first moment and real squared isometry;
`SHE`, `lm:stat`, lane B repair 1. The mass identity is retained for its
original witness, with all its spatial integrability conditions. -/
theorem stationary_brownian_start_tested_mass_normalized_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
    ∃ J : GreensCDRP.walshDomain μ 0 G →ₗᵢ[ℝ] Lp ℝ 2 μ,
      GreensCDRP.IsWalshIntegral μ (fun h p => W h p.1) 0 G J ∧
      ∀ (t : ℝ) (ht : 0 < t) (_ht1 : t ≤ 1),
        let H := fun (p : BrownianStartSample Ω) x =>
          ∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)
        let K := fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
          if hs : q.2.1 ∈ Ioo 0 t then
            (∫ x, φ x * GreensCDRP.heat (t - q.2.1) (x - q.2.2)) *
              brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0
        (∀ s y : ℝ, s ∈ Ioo 0 t →
          Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
        ∃ X X' : GreensCDRP.walshDomain μ 0 G,
          ((X : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
            =ᵐ[μ.prod volume] K ∧
          ((X' : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
            =ᵐ[μ.prod volume] (fun q => K q / R q.1) ∧
          (J X' : BrownianStartSample Ω → ℝ) =ᵐ[μ]
            (fun p => (J X : BrownianStartSample Ω → ℝ) p / R p) ∧
          (∀ᵐ p ∂μ,
            (∀ x, Integrable (fun y => GreensCDRP.heat t (x - y) * Real.exp (p.2 y))) ∧
            Integrable (fun x => φ x * brownianStartValue 0 (U p) t ht.le x) ∧
            Integrable (fun x => φ x * Real.exp (p.2 x)) ∧ 0 < R p ∧
            Integrable (fun x => φ x * (H p x - Real.exp (p.2 x))) ∧
            (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) - R p =
              (∫ x, φ x * (H p x - Real.exp (p.2 x))) + (J X) p) ∧
          Integrable (fun p => (J X : BrownianStartSample Ω → ℝ) p / R p) μ ∧
          (∫ p, (J X : BrownianStartSample Ω → ℝ) p / R p ∂μ) = 0 ∧
          Integrable (fun p => ((J X : BrownianStartSample Ω → ℝ) p / R p) ^ 2) μ ∧
          Integrable (fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
            (K q / R q.1) ^ 2) (μ.prod volume) ∧
          (∀ᵐ q : ℝ × ℝ ∂volume, Integrable (fun p => (K (p, q) / R p) ^ 2) μ) ∧
          Integrable (fun q : ℝ × ℝ => ∫ p, (K (p, q) / R p) ^ 2 ∂μ) volume ∧
          (∫ p, ((J X : BrownianStartSample Ω → ℝ) p / R p) ^ 2 ∂μ) =
            ∫ q in Ioo 0 t ×ˢ (univ : Set ℝ), ∫ p, (K (p, q) / R p) ^ 2 ∂μ := by
  intro μ R X₀ G
  obtain ⟨_, _, hexp⟩ := stationary_brownian_start_tested_mass_moment_expansion
    φ hφpos a A ha hφ
  obtain ⟨J, hJ, htime⟩ := hexp Ω P W hW Z hZ BM hBM U hUm hU
  refine ⟨J, hJ, ?_⟩
  intro t ht ht1 H K
  obtain ⟨hkernel, X, hX, _, _, hpath⟩ := htime t ht ht1
  obtain ⟨_, hpos, hnorm⟩ := stationary_brownian_start_normalized_walsh_moments
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ J hJ t ht ht1
  obtain ⟨X', hX', hpull, hrest⟩ := hnorm X hX
  refine ⟨hkernel, X, X', hX, hX', hpull, ?_, hrest⟩
  filter_upwards [hpath, hpos] with p hp hpositive
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hpositive.2, hp.2.2.2⟩

private theorem brownian_exp_memLp_four
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) (y : ℝ) :
    MemLp (fun p : BrownianStartSample Ω => Real.exp (p.2 y)) 4 (P.prod BM) ∧
    eLpNorm (fun p : BrownianStartSample Ω => Real.exp (p.2 y)) 4 (P.prod BM) =
      ENNReal.ofReal (Real.exp (2 * |y|)) := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  obtain ⟨hi, hmean⟩ := hb.integrable_exp_mul_eval_provider 4 y
  have hm : Measurable (fun p : BrownianStartSample Ω => Real.exp (p.2 y)) :=
    ((ContinuousMap.measurable_eval y).comp measurable_snd).exp
  have hpow (p : BrownianStartSample Ω) :
      ‖Real.exp (p.2 y)‖ ^ (4 : ℝ) = Real.exp (4 * p.2 y) := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_mul, mul_comm]
  have hf : MemLp (fun p : BrownianStartSample Ω => Real.exp (p.2 y)) 4 (P.prod BM) :=
    (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by norm_num)).mp
      (by simpa only [ENNReal.toReal_ofNat, hpow] using hi.comp_snd P)
  refine ⟨hf, ?_⟩
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, hpow]
  have hprodmean : (∫ p : BrownianStartSample Ω, Real.exp (4 * p.2 y) ∂P.prod BM) =
      ∫ B, Real.exp (4 * B y) ∂BM := by
    simpa only [probReal_univ, one_smul] using
      (integral_fun_snd (μ := P) (ν := BM) (fun B : C(ℝ, ℝ) => Real.exp (4 * B y)))
  rw [hprodmean, hmean, ← Real.exp_mul]
  congr 2
  ring

private theorem integral_sq_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : MemLp f 2 μ) (b : ℝ) (hb : 0 ≤ b)
    (hbound : eLpNorm f 2 μ ≤ ENNReal.ofReal b) : (∫ p, (f p) ^ 2 ∂μ) ≤ b ^ 2 := by
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal hb] at hr
  have heq : (∫ p, (f p) ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
    rw [← Lp.norm_toLp f hf, ← integral_sq_eq_norm_sq μ (hf.toLp f)]
    exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun x : ℝ => x ^ 2)).symm
  rw [heq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2

/-- The proposed short-time variance coefficient is integrable under the
original product law, with its numerator's spatial integrability and the
positivity of its exact initial denominator; `SHE`, `lm:stat`, lane B repair 1. -/
theorem StationaryMean.brownian_initial_tested_variance_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
    (∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧ 0 < R p ∧
      Integrable (fun y => (φ y) ^ 2 * Real.exp (2 * p.2 y))) ∧
    Integrable (fun p => (∫ y, (φ y) ^ 2 * Real.exp (2 * p.2 y)) / (R p) ^ 2) μ := by
  intro μ R
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv,
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul] <;> norm_num⟩
  obtain ⟨hpos, hInv⟩ := brownian_initial_tested_mass_inv_memLp_four
    P BM hBM φ hφpos a A (by linarith only [ha]) hφ
  have hA : 0 < A := by
    have h := (abs_pos.mpr (hφpos 0).ne').trans_le (hφ 0)
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using h
  let N := eLpNorm (fun p => (R p)⁻¹) 4 μ
  let C := (1 + N.toReal) * A
  have hNfin : N ≠ ∞ := hInv.eLpNorm_ne_top
  have hN : N ≤ ENNReal.ofReal (1 + N.toReal) := by
    calc
      N = ENNReal.ofReal N.toReal := (ENNReal.ofReal_toReal hNfin).symm
      _ ≤ ENNReal.ofReal (1 + N.toReal) :=
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  have hC : 0 < C := mul_pos (by positivity) hA
  let f := fun q : BrownianStartSample Ω × ℝ => (φ q.2 * Real.exp (q.1.2 q.2)) / R q.1
  have hRm : Measurable R :=
    ((φ.continuous.measurable.comp measurable_snd).mul
      continuous_eval.measurable.exp).stronglyMeasurable.integral_prod_right'.measurable.comp
        measurable_snd
  have hfm : Measurable f :=
    ((φ.continuous.measurable.comp measurable_snd).mul
      (continuous_eval.measurable.comp (show Measurable
        (fun q : BrownianStartSample Ω × ℝ => (q.1.2, q.2)) from by fun_prop)).exp).div
          (hRm.comp measurable_fst)
  have hsection (y : ℝ) : MemLp (fun p => f (p, y)) 2 μ ∧
      eLpNorm (fun p => f (p, y)) 2 μ ≤ ENNReal.ofReal (C * Real.exp (-(a - 2) * |y|)) := by
    obtain ⟨hb, hbnorm⟩ := brownian_exp_memLp_four P BM hBM y
    have heq : (fun p => f (p, y)) =
        (fun p => (R p)⁻¹ * (φ y * Real.exp (p.2 y))) := by
      funext p
      dsimp only [f]
      rw [div_eq_mul_inv]
      ring
    rw [heq]
    refine ⟨hInv.fun_mul (hb.const_mul (φ y)), ?_⟩
    have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := μ) (p := 4) (q := 4) (r := 2)
      (φ := fun p => (R p)⁻¹) (f := fun p => φ y * Real.exp (p.2 y)) (by norm_num)
    have hscale : eLpNorm (fun p : BrownianStartSample Ω => φ y * Real.exp (p.2 y)) 4 μ =
        ENNReal.ofReal |φ y| * eLpNorm (fun p : BrownianStartSample Ω => Real.exp (p.2 y)) 4 μ := by
      rw [show (fun p : BrownianStartSample Ω => φ y * Real.exp (p.2 y)) =
        (φ y) • (fun p : BrownianStartSample Ω => Real.exp (p.2 y)) from rfl,
        eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
    rw [hscale, hbnorm] at hh
    refine hh.trans ((mul_le_mul' hN (mul_le_mul' (ENNReal.ofReal_le_ofReal (hφ y)) le_rfl)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [C]
    rw [mul_assoc A, ← Real.exp_add, ← mul_assoc]
    exact congrArg (fun z : ℝ => ((1 + N.toReal) * A) * Real.exp z) (by ring)
  let g := fun y : ℝ => C ^ 2 * Real.exp (-(2 * (a - 2)) * |y|)
  have hg : Integrable g := (integrable_exp_neg_mul_abs (by linarith only [ha])).const_mul _
  have hbound (y : ℝ) : (∫ p, f (p, y) ^ 2 ∂μ) ≤ g y := by
    have h := integral_sq_le_of_eLpNorm_le μ _ (hsection y).1
      (C * Real.exp (-(a - 2) * |y|)) (by positivity) (hsection y).2
    refine h.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  -- Tonelli/Fubini retains both the spatial integral and its finite expectation.
  have hprod : Integrable (fun q => (f q) ^ 2) (μ.prod volume) := by
    apply (integrable_prod_iff' (hfm.pow_const 2).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun y => (hsection y).1.integrable_sq, ?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    have hm := ((hfm.pow_const 2).stronglyMeasurable.integral_prod_left'
      (μ := μ)).measurable
    apply hg.mono' hm.aestronglyMeasurable
    filter_upwards [] with y
    simpa only [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] using hbound y
  have hformula (p : BrownianStartSample Ω) :
      (∫ y, f (p, y) ^ 2) = (∫ y, (φ y) ^ 2 * Real.exp (2 * p.2 y)) / (R p) ^ 2 := by
    simp only [f, div_pow, mul_pow, ← Real.exp_nat_mul]
    exact integral_div _ _
  refine ⟨?_, hprod.integral_prod_left.congr (ae_of_all _ hformula)⟩
  filter_upwards [hpos, hprod.prod_right_ae] with p hp hsp
  refine ⟨hp.1, hp.2, (hsp.const_mul (R p ^ 2)).congr ?_⟩
  apply ae_of_all
  intro y
  dsimp only [f]
  rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hp.2.ne'), mul_pow, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]

end KPZErgodicity
