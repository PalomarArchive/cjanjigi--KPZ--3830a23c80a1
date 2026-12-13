module

public import KPZErgodicity.Main.Green.StationaryMeanDriftMoments
public import KPZErgodicity.Main.Green.StationaryMeanWalshMesh

@[expose] public section

/-! # Logarithm expansion of the stationary tested mass

Source labels: `SHE`, `lm:stat`, lane B repair 1. All ratios below use
the original positive tested masses on the noise–Brownian product law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity

local instance : ENNReal.HolderTriple 12 12 6 :=
  ENNReal.HolderTriple.of_toReal (by constructor <;> norm_num)

private theorem memLp_inverse_of_negative_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : AEMeasurable f μ) (hpos : ∀ᵐ p ∂μ, 0 < f p)
    (q : ℝ≥0∞) (hq : q ≠ 0) (hqtop : q ≠ ⊤)
    (hi : Integrable (fun p => f p ^ (-q.toReal)) μ) :
    MemLp (fun p => (f p)⁻¹) q μ := by
  apply (integrable_norm_rpow_iff hf.inv.aestronglyMeasurable hq hqtop).mp
  apply hi.congr
  filter_upwards [hpos] with p hp
  change f p ^ (-q.toReal) = ‖(f p)⁻¹‖ ^ q.toReal
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le), Real.rpow_neg_eq_inv_rpow]

private theorem norm_product_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    eLpNorm (fun x => f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ :=
  eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable

/-- The actual relative tested-mass increment is in `L⁶`, uniformly of
order `sqrt(t)` for `0 < t ≤ 1`; `SHE`, `lm:stat`, lane B repair 1.
The stochastic term is the witness in the accepted moment expansion. -/
theorem stationary_brownian_start_tested_mass_ratio_increment_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (hreg : ContDiff ℝ 2 φ)
    (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      let X := fun p => ∫ x, φ x * brownianStartValue 0 (U p) t ht.le x
      let Q := fun p => X p / R p
      (∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
        Integrable (fun x => φ x * brownianStartValue 0 (U p) t ht.le x) ∧
        0 < R p ∧ 0 < X p ∧ 0 < Q p) ∧
      MemLp (fun p => Q p - 1) 6 μ ∧
      eLpNorm (fun p => Q p - 1) 6 μ ≤ ENNReal.ofReal (C * Real.sqrt t) := by
  let μ := P.prod BM
  let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  obtain ⟨hRdomain, hRmoment⟩ :=
    StationaryMean.brownian_initial_tested_mass_inverse_moment
      P BM hBM φ hφpos a A ha0 hφ 12 (by norm_num)
  have hRbase : Measurable (fun B : C(ℝ, ℝ) => ∫ x, φ x * Real.exp (B x)) :=
    ((φ.continuous.measurable.comp measurable_snd).mul
      continuous_eval.measurable.exp).stronglyMeasurable.integral_prod_right'.measurable
  have hRm : Measurable R := hRbase.comp measurable_snd
  have hRi : MemLp (fun p => (R p)⁻¹) 12 μ :=
    memLp_inverse_of_negative_moment hRm.aemeasurable
      (hRdomain.mono fun _ hp => hp.2) 12 (by norm_num) (by norm_num) hRmoment
  obtain ⟨CD, hCD, hD⟩ := stationary_brownian_start_drift_memLp_twelve
    P W hW Z hZ BM hBM U hUm hU φ hφpos hreg a A ha hφ hφ₂
  obtain ⟨CM, hCM, hM⟩ :=
    stationary_brownian_start_tested_mass_moment_expansion φ hφpos a A ha hφ
  obtain ⟨J, _, hJ⟩ := hM Ω P W hW Z hZ BM hBM U hUm hU
  let K := (eLpNorm (fun p => (R p)⁻¹) 12 μ).toReal
  refine ⟨1 + (CD + CM) * K, by dsimp only [K]; positivity, ?_⟩
  intro t ht ht1
  dsimp only
  let X := fun p => ∫ x, φ x * brownianStartValue 0 (U p) t ht.le x
  let D := fun p : BrownianStartSample Ω => ∫ x, φ x *
    ((∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) - Real.exp (p.2 x))
  obtain ⟨_, _, hDmem, hDnorm⟩ := hD t ht ht1
  obtain ⟨_, Y, _, hYmem, hYnorm, hpath⟩ := hJ t ht ht1
  obtain ⟨_, hXdomain, _⟩ := stationary_brownian_start_tested_mass_law
    P W hW Z hZ BM hBM U hU ⟨t, ht.le⟩ φ hφpos a A ha0 hφ
  have hdomain : ∀ᵐ p ∂μ,
      Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
      Integrable (fun x => φ x * brownianStartValue 0 (U p) t ht.le x) ∧
      0 < R p ∧ 0 < X p ∧ 0 < X p / R p := by
    filter_upwards [hRdomain, hXdomain] with p hp hxp
    exact ⟨hp.1, hxp.1, hp.2, hxp.2, div_pos hxp.2 hp.2⟩
  -- Use the same drift and Walsh witnesses on their common event.
  have heq : (fun p => X p / R p - 1) =ᵐ[μ]
      (fun p => (D p + (J Y) p) * (R p)⁻¹) := by
    filter_upwards [hpath, hRdomain] with p hp hRp
    have hbalance : X p - R p = D p + (J Y) p := hp.2.2.2.2
    rw [← hbalance]
    have hne : R p ≠ 0 := hRp.2.ne'
    field_simp [hne]
  have hsum : MemLp (fun p => D p + (J Y) p) 12 μ := hDmem.add hYmem
  have hprod : MemLp (fun p => (D p + (J Y) p) * (R p)⁻¹) 6 μ := hsum.mul hRi
  refine ⟨hdomain, (memLp_congr_ae heq).mpr hprod, ?_⟩
  rw [eLpNorm_congr_ae heq]
  have htime : t ≤ Real.sqrt t := by
    have hs := Real.sq_sqrt ht.le
    have hs1 : Real.sqrt t ≤ 1 := (Real.sqrt_le_one).mpr ht1
    nlinarith only [hs, hs1, Real.sqrt_nonneg t]
  have hsumNorm : eLpNorm (fun p => D p + (J Y) p) 12 μ ≤
      ENNReal.ofReal ((CD + CM) * Real.sqrt t) := by
    calc
      _ ≤ eLpNorm D 12 μ + eLpNorm (J Y : BrownianStartSample Ω → ℝ) 12 μ :=
        eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal (CD * t) + ENNReal.ofReal CM * ENNReal.ofReal (Real.sqrt t) :=
        add_le_add hDnorm hYnorm
      _ ≤ ENNReal.ofReal (CD * Real.sqrt t) +
          ENNReal.ofReal (CM * Real.sqrt t) := by
        rw [ENNReal.ofReal_mul hCM.le]
        exact add_le_add (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left htime hCD.le)) le_rfl
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  calc
    _ ≤ eLpNorm (fun p => D p + (J Y) p) 12 μ *
        eLpNorm (fun p => (R p)⁻¹) 12 μ := norm_product_le hsum hRi
    _ ≤ ENNReal.ofReal ((CD + CM) * Real.sqrt t) * ENNReal.ofReal K := by
      rw [ENNReal.ofReal_toReal hRi.eLpNorm_ne_top]
      exact mul_le_mul' hsumNorm le_rfl
    _ = ENNReal.ofReal (((CD + CM) * Real.sqrt t) * K) :=
      (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [Real.sqrt_nonneg t]

private theorem measurable_tested_solution_mass
    {Ω : Type*} [MeasurableSpace Ω]
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (φ : C(ℝ, ℝ)) (t : ℝ) (ht : 0 ≤ t) :
    Measurable (fun p => ∫ x, φ x * brownianStartValue 0 (U p) t ht x) := by
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hu : Measurable (fun v : BrownianStartSample Ω × ℝ =>
      brownianStartValue 0 (U v.1) t ht v.2) :=
    continuous_eval.measurable.comp
      (((measurable_subtype_coe.comp hUm).comp measurable_fst).prodMk (by fun_prop))
  exact ((φ.continuous.measurable.comp measurable_snd).mul hu).stronglyMeasurable.integral_prod_right'.measurable

local instance : ENNReal.HolderTriple 8 8 4 :=
  ENNReal.HolderTriple.of_toReal (by constructor <;> norm_num)

local instance : ENNReal.HolderTriple 4 4 2 :=
  ENNReal.HolderTriple.of_toReal (by constructor <;> norm_num)

/-- The inverse of the actual terminal tested-mass ratio is uniformly
bounded in `L²` for `0 < t ≤ 1`; `SHE`, `lm:stat`, lane B repair 1.
Stationarity supplies the inverse eighth moment of the mass divided by
the value at zero. Two Hölder steps require no independence. -/
theorem stationary_brownian_start_tested_mass_ratio_inverse_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x)
    (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      let Q := fun p => (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) / R p
      (∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
        Integrable (fun x => φ x * brownianStartValue 0 (U p) t ht.le x) ∧
        0 < R p ∧ 0 < ∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) ∧
      MemLp (fun p => (Q p)⁻¹) 2 μ ∧
      eLpNorm (fun p => (Q p)⁻¹) 2 μ ≤ ENNReal.ofReal C := by
  let μ := P.prod BM
  let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  have hRbase : Measurable (fun B : C(ℝ, ℝ) => ∫ x, φ x * Real.exp (B x)) :=
    ((φ.continuous.measurable.comp measurable_snd).mul
      continuous_eval.measurable.exp).stronglyMeasurable.integral_prod_right'.measurable
  have hRm : Measurable R := hRbase.comp measurable_snd
  obtain ⟨hRdomain, hRnegative⟩ :=
    StationaryMean.brownian_initial_tested_mass_inverse_moment
      P BM hBM φ hφpos a A ha0 hφ 8 (by norm_num)
  have hRi : MemLp (fun p => (R p)⁻¹) 8 μ :=
    memLp_inverse_of_negative_moment hRm.aemeasurable
      (hRdomain.mono fun _ hp => hp.2) 8 (by norm_num) (by norm_num) hRnegative
  -- The initial mass is dominated by the accepted Brownian L¹² envelope.
  obtain ⟨hEspace, hE⟩ :=
    StationaryMean.brownian_exponential_envelope_memLp_twelve P BM hBM a ha
  have hA : 0 ≤ A := by
    have h0 := (abs_nonneg (φ 0)).trans (hφ 0)
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using h0
  have hR12 : MemLp R 12 μ := by
    apply (hE.const_mul A).mono' hRm.aestronglyMeasurable
    filter_upwards [hEspace] with p hp
    calc
      ‖R p‖ ≤ ∫ x, A * (Real.exp (-a * |x|) * Real.exp (p.2 x)) := by
        apply norm_integral_le_of_norm_le (hp.const_mul A) (ae_of_all _ fun x => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (mul_le_mul_of_nonneg_right (hφ x) (Real.exp_nonneg _)).trans_eq (by ring)
      _ = A * ∫ x, Real.exp (-a * |x|) * Real.exp (p.2 x) := integral_const_mul _ _
  have hR8 : MemLp R 8 μ := hR12.mono_exponent (by norm_num)
  obtain ⟨K, hK, hH⟩ :=
    stationary_brownian_start_power_window_bound (-4) 1 (Or.inl (by norm_num))
  let B := (eLpNorm R 8 μ).toReal * (eLpNorm (fun p => (R p)⁻¹) 8 μ).toReal
  let L := K ^ (1 / 4 : ℝ)
  refine ⟨1 + B * L, by dsimp only [B, L]; positivity, ?_⟩
  intro t ht ht1
  dsimp only
  let X := fun p => ∫ x, φ x * brownianStartValue 0 (U p) t ht.le x
  let H := fun p => brownianStartValue 0 (U p) t ht.le 0
  let S := fun p => X p / H p
  have hXm : Measurable X := measurable_tested_solution_mass U hUm φ t ht.le
  have hHm : Measurable H :=
    (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp hUm)
  have hHpos (p) : 0 < H p := (U p).2 _
  have hSm : Measurable S := hXm.div hHm
  obtain ⟨_, hXdomain, hlaw⟩ := stationary_brownian_start_tested_mass_law
    P W hW Z hZ BM hBM U hU ⟨t, ht.le⟩ φ hφpos a A ha0 hφ
  have hsnd : IdentDistrib (fun p : BrownianStartSample Ω => p.2)
      (fun B : C(ℝ, ℝ) => B) μ BM :=
    ⟨measurable_snd.aemeasurable, measurable_id.aemeasurable, by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      exact Measure.map_id.symm⟩
  have hloglaw := hlaw.trans (hsnd.comp hRbase.log).symm
  -- Compose the exact stationary logarithm law with exp(-8l).
  have hpow := hloglaw.comp (show Measurable (fun l : ℝ => Real.exp (-8 * l)) by fun_prop)
  have heqS : (fun p => Real.exp (-8 * (Real.log (X p) - Real.log (H p)))) =ᵐ[μ]
      (fun p => S p ^ (-8 : ℝ)) := by
    filter_upwards [hXdomain] with p hp
    rw [← Real.log_div hp.2.ne' (hHpos p).ne',
      Real.rpow_def_of_pos (div_pos hp.2 (hHpos p))]
    congr 1
    ring
  have heqR : (fun p => Real.exp (-8 * Real.log (R p))) =ᵐ[μ]
      (fun p => R p ^ (-8 : ℝ)) := by
    filter_upwards [hRdomain] with p hp
    rw [Real.rpow_def_of_pos hp.2]
    congr 1
    ring
  have hSpow : Integrable (fun p => S p ^ (-8 : ℝ)) μ :=
    (hpow.integrable_iff.mpr (hRnegative.congr heqR.symm)).congr heqS
  have hSpos : ∀ᵐ p ∂μ, 0 < S p :=
    hXdomain.mono fun p hp => div_pos hp.2 (hHpos p)
  have hSi : MemLp (fun p => (S p)⁻¹) 8 μ :=
    memLp_inverse_of_negative_moment hSm.aemeasurable hSpos 8
      (by norm_num) (by norm_num) hSpow
  have hinvlaw := hloglaw.comp (show Measurable (fun l : ℝ => Real.exp (-l)) by fun_prop)
  have hSinorm : eLpNorm (fun p => (S p)⁻¹) 8 μ =
      eLpNorm (fun p => (R p)⁻¹) 8 μ := by
    have hleft : (fun p => Real.exp (-(Real.log (X p) - Real.log (H p)))) =ᵐ[μ]
        (fun p => (S p)⁻¹) := by
      filter_upwards [hXdomain] with p hp
      rw [← Real.log_div hp.2.ne' (hHpos p).ne', Real.exp_neg,
        Real.exp_log (div_pos hp.2 (hHpos p))]
    have hright : (fun p => Real.exp (-Real.log (R p))) =ᵐ[μ]
        (fun p => (R p)⁻¹) := by
      filter_upwards [hRdomain] with p hp
      rw [Real.exp_neg, Real.exp_log hp.2]
    exact (eLpNorm_congr_ae hleft).symm.trans
      ((hinvlaw.eLpNorm_eq 8).trans (eLpNorm_congr_ae hright))
  -- The height inverse has a uniform fourth moment at the origin.
  obtain ⟨hHiPow, hHiIntegral⟩ := hH Ω P W hW Z hZ BM hBM U hUm hU ⟨t, ht.le⟩ ht1 0
  have hHi : MemLp (fun p => (H p)⁻¹) 4 μ :=
    memLp_inverse_of_negative_moment hHm.aemeasurable
      (ae_of_all _ hHpos) 4 (by norm_num) (by norm_num) hHiPow
  have hHinorm : eLpNorm (fun p => (H p)⁻¹) 4 μ ≤ ENNReal.ofReal L := by
    rw [hHi.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [L]
    norm_num only [ENNReal.toReal_ofNat, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
    apply Real.rpow_le_rpow (integral_nonneg fun p => by positivity) _ (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, abs_zero, mul_zero, zero_div,
      Real.exp_zero, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (hHpos _).le),
      Real.rpow_neg_eq_inv_rpow] using hHiIntegral
  -- Hölder at 8×8→4 and 4×4→2 controls the actual ratio inverse.
  have hRS : MemLp (fun p => R p * (S p)⁻¹) 4 μ := hR8.mul hSi
  have hRSH : MemLp (fun p => (R p * (S p)⁻¹) * (H p)⁻¹) 2 μ := hRS.mul hHi
  have heq : (fun p => (X p / R p)⁻¹) =ᵐ[μ]
      (fun p => (R p * (S p)⁻¹) * (H p)⁻¹) := by
    filter_upwards [] with p
    dsimp only [S]
    field_simp [(hHpos p).ne']
  have hdomain : ∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
      Integrable (fun x => φ x * brownianStartValue 0 (U p) t ht.le x) ∧
      0 < R p ∧ 0 < X p := by
    filter_upwards [hRdomain, hXdomain] with p hp hxp
    exact ⟨hp.1, hxp.1, hp.2, hxp.2⟩
  refine ⟨hdomain, (memLp_congr_ae heq).mpr hRSH, ?_⟩
  rw [eLpNorm_congr_ae heq]
  calc
    _ ≤ eLpNorm (fun p => R p * (S p)⁻¹) 4 μ * eLpNorm (fun p => (H p)⁻¹) 4 μ :=
      norm_product_le hRS hHi
    _ ≤ (eLpNorm R 8 μ * eLpNorm (fun p => (R p)⁻¹) 8 μ) * ENNReal.ofReal L := by
      exact mul_le_mul' ((norm_product_le hR8 hSi).trans_eq (by rw [hSinorm])) hHinorm
    _ = ENNReal.ofReal (B * L) := by
      dsimp only [B]
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hR8.eLpNorm_ne_top,
        ENNReal.ofReal_toReal hRi.eLpNorm_ne_top]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)

private theorem abs_integral_le_of_eLpNorm_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) {C : ℝ} (hC : 0 ≤ C)
    (hn : eLpNorm f 1 μ ≤ ENNReal.ofReal C) : |∫ p, f p ∂μ| ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  calc
    ENNReal.ofReal |∫ p, f p ∂μ| = ‖∫ p, f p ∂μ‖ₑ :=
      (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ ∫⁻ p, ‖f p‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm f 1 μ := (eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable).symm
    _ ≤ _ := hn

/-- The logarithm of the actual tested-mass ratio has an integrable
second-order Taylor expansion, with expected remainder `O(t sqrt(t))`
uniformly for `0 < t ≤ 1`; `SHE`, `lm:stat`, lane B repair 1. -/
theorem stationary_brownian_start_tested_log_taylor
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (hreg : ContDiff ℝ 2 φ)
    (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      let Q := fun p => (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) / R p
      let Δ := fun p => Q p - 1
      let E := fun p => Real.log (Q p) - Δ p + Δ p ^ 2 / 2
      (∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
        Integrable (fun x => φ x * brownianStartValue 0 (U p) t ht.le x) ∧
        0 < R p ∧ 0 < ∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) ∧
      Integrable E μ ∧ |∫ p, E p ∂μ| ≤ C * t * Real.sqrt t ∧
      Integrable (fun p => Real.log (Q p)) μ ∧ Integrable Δ μ ∧
      Integrable (fun p => Δ p ^ 2) μ ∧
      (∫ p, Real.log (Q p) ∂μ) = (∫ p, Δ p ∂μ) -
        (1 / 2) * (∫ p, Δ p ^ 2 ∂μ) + ∫ p, E p ∂μ := by
  let μ := P.prod BM
  let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
  obtain ⟨CD, hCD, hD⟩ := stationary_brownian_start_tested_mass_ratio_increment_bound
    P W hW Z hZ BM hBM U hUm hU φ hφpos hreg a A ha hφ hφ₂
  obtain ⟨CI, hCI, hI⟩ := stationary_brownian_start_tested_mass_ratio_inverse_bound
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ
  refine ⟨CD ^ 3 * (1 + CI), by positivity, ?_⟩
  intro t ht ht1
  dsimp only
  let Q := fun p => (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) / R p
  let Δ := fun p => Q p - 1
  let E := fun p => Real.log (Q p) - Δ p + Δ p ^ 2 / 2
  obtain ⟨hdomain, hΔ, hΔnorm⟩ := hD t ht ht1
  obtain ⟨_, hinv, hinvnorm⟩ := hI t ht ht1
  have hQm : AEMeasurable Q μ := by
    have hm := hΔ.aestronglyMeasurable.aemeasurable.add_const 1
    convert hm using 1
    funext p
    exact (sub_add_cancel (Q p) 1).symm
  -- The absolute cube lies in L², with the cubed L⁶ bound.
  have hcube : MemLp (fun p => |Δ p| ^ 3) 2 μ := by
    have hd : MemLp Δ 6 μ := hΔ
    have hc := hd.norm_rpow_div 3
    have hdiv : (6 : ℝ≥0∞) / 3 = 2 := by
      rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
        ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, hdiv] using hc
  have hcubenorm : eLpNorm (fun p => |Δ p| ^ 3) 2 μ ≤
      ENNReal.ofReal (CD ^ 3 * t * Real.sqrt t) := by
    calc
      _ = eLpNorm Δ 6 μ ^ (3 : ℝ) := by
        simpa only [Real.norm_eq_abs, Real.rpow_ofNat,
          ENNReal.ofReal_ofNat, show (2 : ℝ≥0∞) * 3 = 6 by norm_num] using
          eLpNorm_norm_rpow (p := 2) Δ hΔ.aestronglyMeasurable (by norm_num : (0 : ℝ) < 3)
      _ ≤ ENNReal.ofReal (CD * Real.sqrt t) ^ (3 : ℝ) :=
        ENNReal.rpow_le_rpow hΔnorm (by norm_num)
      _ = _ := by
        rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [mul_pow, pow_succ (Real.sqrt t) 2, Real.sq_sqrt ht.le]
        ring
  have hcubei : Integrable (fun p => |Δ p| ^ 3) μ := hcube.integrable (by norm_num)
  -- Cauchy–Schwarz uses the actual terminal inverse ratio.
  have hweight : Integrable (fun p => |Δ p| ^ 3 * (Q p)⁻¹) μ := hcube.integrable_mul hinv
  have hcubeMean : (∫ p, |Δ p| ^ 3 ∂μ) ≤ CD ^ 3 * t * Real.sqrt t :=
    (le_abs_self _).trans (abs_integral_le_of_eLpNorm_le hcubei (by positivity)
      ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans hcubenorm))
  have hweightMean : (∫ p, |Δ p| ^ 3 * (Q p)⁻¹ ∂μ) ≤
      (CD ^ 3 * t * Real.sqrt t) * CI := by
    apply (le_abs_self _).trans (abs_integral_le_of_eLpNorm_le hweight (by positivity) ?_)
    exact (norm_product_le hcube hinv).trans
      ((mul_le_mul' hcubenorm hinvnorm).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)
  obtain ⟨hEi, hEnorm⟩ := StationaryMean.integrable_log_remainder_of_integrable_cube_mul_inv
    μ Q hQm (hdomain.mono fun _ hp => hp.2.2.2.2) hcubei hweight
  have hΔi : Integrable Δ μ := hΔ.integrable (by norm_num)
  have hΔsq : Integrable (fun p => Δ p ^ 2) μ :=
    (memLp_two_iff_integrable_sq hΔ.aestronglyMeasurable).mp
      (hΔ.mono_exponent (by norm_num))
  have hlog : Integrable (fun p => Real.log (Q p)) μ := by
    have he : Integrable E μ := hEi
    apply ((he.add hΔi).sub (hΔsq.div_const 2)).congr
    filter_upwards [] with p
    change (Real.log (Q p) - Δ p + Δ p ^ 2 / 2) + Δ p - Δ p ^ 2 / 2 = Real.log (Q p)
    ring
  refine ⟨hdomain.mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩,
    hEi, ?_, hlog, hΔi, hΔsq, ?_⟩
  · have hsum := add_le_add hcubeMean hweightMean
    calc
      _ ≤ ((∫ p, |Δ p| ^ 3 ∂μ) + ∫ p, |Δ p| ^ 3 * (Q p)⁻¹ ∂μ) / 3 := hEnorm
      _ ≤ ((CD ^ 3 * t * Real.sqrt t) + (CD ^ 3 * t * Real.sqrt t) * CI) / 3 :=
        div_le_div_of_nonneg_right hsum (by norm_num)
      _ ≤ _ := by
        have hb : 0 ≤ CD ^ 3 * t * Real.sqrt t := by positivity
        nlinarith only [hb, mul_nonneg hb hCI.le]
  · have he : (∫ p, E p ∂μ) = (∫ p, Real.log (Q p) ∂μ) -
        (∫ p, Δ p ∂μ) + (∫ p, Δ p ^ 2 ∂μ) / 2 := by
      dsimp only [E]
      have hsub : Integrable (fun p => Real.log (Q p) - Δ p) μ := hlog.sub hΔi
      rw [integral_add hsub (hΔsq.div_const 2), integral_sub hlog hΔi,
        integral_div]
    linarith only [he]

/-- The expected logarithm of the tested-mass ratio equals the expected
height at zero on the original product law; `SHE`, `lm:stat`, lane B
repair 1. The initial positive and inverse moments justify every
logarithmic expectation in the stationary mass balance. -/
theorem stationary_brownian_start_tested_log_height_readout
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x)
    (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (t : Set.Ici (0 : ℝ)) :
    let μ := P.prod BM
    let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
    let X := fun p => ∫ x, φ x * brownianStartValue 0 (U p) t t.2 x
    let H := fun p => brownianStartValue 0 (U p) t t.2 0
    let Q := fun p => X p / R p
    (∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
      Integrable (fun x => φ x * brownianStartValue 0 (U p) t t.2 x) ∧
      0 < R p ∧ 0 < X p) ∧
    Integrable (fun p => Real.log (R p)) μ ∧
    Integrable (fun p => Real.log (X p)) μ ∧
    Integrable (fun p => Real.log (H p)) μ ∧
    Integrable (fun p => Real.log (Q p)) μ ∧
    (∫ p, Real.log (Q p) ∂μ) = ∫ p, Real.log (H p) ∂μ := by
  let μ := P.prod BM
  let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
  let X := fun p => ∫ x, φ x * brownianStartValue 0 (U p) t t.2 x
  let H := fun p => brownianStartValue 0 (U p) t t.2 0
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  obtain ⟨hRdomain, hnegative⟩ :=
    StationaryMean.brownian_initial_tested_mass_inverse_moment
      P BM hBM φ hφpos a A ha0 hφ 1 zero_lt_one
  obtain ⟨_, hpositive, _, _⟩ := brownian_tested_exponential_integrable
    BM hBM φ (fun x => (hφpos x).le) a A 1 (by linarith only [ha]) hφ
  have hRi : Integrable R μ := by simpa only [one_mul] using hpositive.comp_snd P
  have hRinv : Integrable (fun p => (R p)⁻¹) μ := by
    simpa only [Real.rpow_neg_one] using hnegative
  -- Positive and inverse first moments control the initial logarithm.
  have hRlog : Integrable (fun p => Real.log (R p)) μ :=
    KPZInvariance.integrable_log_of_integrable_inv hRi hRinv
      (hRdomain.mono fun _ hp => hp.2)
  have hHlog : Integrable (fun p => Real.log (H p)) μ :=
    (stationary_brownian_start_height_integrable P W hW Z hZ BM hBM U hUm hU t 0).1
  obtain ⟨_, hXdomain, hlaw⟩ := stationary_brownian_start_tested_mass_law
    P W hW Z hZ BM hBM U hU t φ hφpos a A ha0 hφ
  have hRbase : Measurable (fun B : C(ℝ, ℝ) => ∫ x, φ x * Real.exp (B x)) :=
    ((φ.continuous.measurable.comp measurable_snd).mul
      continuous_eval.measurable.exp).stronglyMeasurable.integral_prod_right'.measurable
  have hsnd : IdentDistrib (fun p : BrownianStartSample Ω => p.2)
      (fun B : C(ℝ, ℝ) => B) μ BM :=
    ⟨measurable_snd.aemeasurable, measurable_id.aemeasurable, by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      exact Measure.map_id.symm⟩
  -- Pull the stationary mass law back along the measure-preserving second coordinate.
  have hbalance := hlaw.trans (hsnd.comp hRbase.log).symm
  change IdentDistrib (fun p => Real.log (X p) - Real.log (H p))
    (fun p => Real.log (R p)) μ μ at hbalance
  have hXlog : Integrable (fun p => Real.log (X p)) μ := by
    convert (hbalance.integrable_iff.mpr hRlog).add hHlog using 1
    funext p
    change Real.log (X p) = (Real.log (X p) - Real.log (H p)) + Real.log (H p)
    ring
  have heq : (fun p => Real.log (X p / R p)) =ᵐ[μ]
      (fun p => Real.log (X p) - Real.log (R p)) := by
    filter_upwards [hRdomain, hXdomain] with p hp hxp
    exact Real.log_div hxp.2.ne' hp.2.ne'
  refine ⟨?_, hRlog, hXlog, hHlog, (hXlog.sub hRlog).congr heq.symm, ?_⟩
  · filter_upwards [hRdomain, hXdomain] with p hp hxp
    exact ⟨hp.1, hxp.1, hp.2, hxp.2⟩
  · rw [integral_congr_ae heq, integral_sub hXlog hRlog]
    have he := hbalance.integral_eq
    rw [integral_sub hXlog hHlog] at he
    linarith only [he]

/-- The expected logarithm remainder divided by time tends to zero from
the right; `SHE`, `lm:stat`, lane B repair 1. Positive times are restricted
to the unit window, and every spatial and probability integral is retained
with its integrability condition. -/
theorem stationary_brownian_start_tested_log_remainder_div_time_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (hreg : ContDiff ℝ 2 φ)
    (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let R := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
    let Q := fun (t : Ioc (0 : ℝ) 1) p =>
      (∫ x, φ x * brownianStartValue 0 (U p) t t.2.1.le x) / R p
    let E := fun t p => Real.log (Q t p) - (Q t p - 1) + (Q t p - 1) ^ 2 / 2
    (∀ t : Ioc (0 : ℝ) 1,
      (∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
        Integrable (fun x => φ x * brownianStartValue 0 (U p) t t.2.1.le x) ∧
        0 < R p ∧ 0 < ∫ x, φ x * brownianStartValue 0 (U p) t t.2.1.le x) ∧
      Integrable (E t) μ) ∧
    Tendsto (fun t : Ioc (0 : ℝ) 1 => (t : ℝ)⁻¹ * ∫ p, E t p ∂μ)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  dsimp only
  obtain ⟨C, _, hT⟩ := stationary_brownian_start_tested_log_taylor
    P W hW Z hZ BM hBM U hUm hU φ hφpos hreg a A ha hφ hφ₂
  refine ⟨fun t => ⟨(hT t t.2.1 t.2.2).1, (hT t t.2.1 t.2.2).2.1⟩, ?_⟩
  -- Divide the uniform O(t sqrt(t)) bound by positive time.
  refine squeeze_zero_norm (a := fun t : Ioc (0 : ℝ) 1 => C * Real.sqrt t) ?_ ?_
  · intro t
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos t.2.1]
    calc
      _ ≤ (t : ℝ)⁻¹ * (C * t * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left (hT t t.2.1 t.2.2).2.2.1 (inv_nonneg.mpr t.2.1.le)
      _ = C * Real.sqrt t := by field_simp [t.2.1.ne']
  · have htime : Tendsto (fun t : Ioc (0 : ℝ) 1 => (t : ℝ))
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (0 : ℝ)) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_apply] using
      ((Real.continuous_sqrt.tendsto 0).comp htime).const_mul C

end KPZErgodicity
