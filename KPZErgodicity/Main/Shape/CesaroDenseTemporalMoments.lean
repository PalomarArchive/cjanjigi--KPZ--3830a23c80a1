module

public import KPZErgodicity.Main.Green.StationaryMeanMoments
public import KPZErgodicity.Main.Busemann.CesaroDenseSpatialLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity

private theorem drifted_unit_power_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample Ω → BrownianStartSolution) (hVm : Measurable V)
    (lam q : ℝ) (hq : q < 0 ∨ 1 ≤ q)
    (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (V p)) :
    Integrable (fun p => brownianStartValue 0 (V p) 1 (by norm_num) 0 ^ q) (P.prod BM) := by
  -- Uniform Green powers and Brownian exponential moments control the integrand.
  obtain ⟨C, hC, hgreen⟩ := StationaryMean.normalized_green_power_window_bound q 1 hq
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  have hpos := GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ
  let μ := P.prod BM
  let ν := gaussianReal 0 (NNReal.mk 1 (by norm_num))
  let b : ℝ := |q * lam| + q ^ 2 / 2
  let F : BrownianStartSample Ω × ℝ → ℝ := fun v =>
    Z v.1.1 (⟨(0, v.2, 1, 0), by change (0 : ℝ) ≤ 1; norm_num⟩, 1) * Real.exp (v.1.2 v.2 + lam * v.2)
  let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
    (show IsClosed GreensCDRP.timeOrderedQuadruples from isClosed_le continuous_fst
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  have hFm : Measurable F := by
    have hz : Measurable (fun v : BrownianStartSample Ω × ℝ =>
        Z v.1.1 (⟨(0, v.2, 1, 0), by change (0 : ℝ) ≤ 1; norm_num⟩, 1)) :=
      continuous_eval.measurable.comp
        ((hZ.1.comp (measurable_fst.comp measurable_fst)).prodMk (by fun_prop))
    exact hz.mul ((continuous_eval.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).add
        (measurable_const.mul measurable_snd)).exp
  have hFp : ∀ᵐ p ∂μ, ∀ y, 0 < F (p, y) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)).ae hpos] with p hp y
    exact mul_pos (hp 0 y 1 0 1 (by norm_num)) (Real.exp_pos _)
  -- Independence factors each section into Green and Brownian moments.
  have hsection (y : ℝ) : Integrable (fun p => F (p, y) ^ q) μ ∧
      (∫ p, F (p, y) ^ q ∂μ) ≤ C * Real.exp (b * |y|) := by
    have hr := hgreen Ω P W hW Z hZ 1 (by norm_num) le_rfl y 0
    have hm := hb.integrable_exp_mul_eval_provider q y
    have heq : (fun p : BrownianStartSample Ω =>
        Z p.1 (⟨(0, y, 1, 0), by change (0 : ℝ) ≤ 1; norm_num⟩, 1) ^ q *
          (Real.exp (q * p.2 y) * Real.exp (q * lam * y))) =ᵐ[μ]
        (fun p => F (p, y) ^ q) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)).ae hpos] with p hp
      dsimp only [F]
      rw [Real.mul_rpow (hp 0 y 1 0 1 (by norm_num)).le (Real.exp_nonneg _), ← Real.exp_mul,
        ← Real.exp_add]
      congr 2; ring
    refine ⟨(hr.1.mul_prod (hm.1.mul_const _)).congr heq, ?_⟩
    rw [integral_congr_ae heq.symm]
    have hprod := integral_prod_mul (μ := P) (ν := BM)
      (fun ω : Ω => Z ω (⟨(0, y, 1, 0), by change (0 : ℝ) ≤ 1; norm_num⟩, 1) ^ q)
      (fun B : C(ℝ, ℝ) => Real.exp (q * B y) * Real.exp (q * lam * y))
    change (∫ p : BrownianStartSample Ω, _ ∂P.prod BM) = _ at hprod
    rw [hprod, integral_mul_const, hm.2]
    have he : q ^ 2 * |y| / 2 + q * lam * y ≤ b * |y| := by
      dsimp [b]
      have ha := le_abs_self ((q * lam) * y)
      rw [abs_mul] at ha
      nlinarith only [ha]
    calc
      _ ≤ C * (Real.exp (q ^ 2 * |y| / 2) * Real.exp (q * lam * y)) :=
        mul_le_mul_of_nonneg_right hr.2 (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ ≤ C * Real.exp (b * |y|) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le
  have hexp := StationaryMean.gaussian_integral_exp_abs_le 0 (NNReal.mk 1 (by norm_num)) 1 b le_rfl (by dsimp [b]; positivity)
  have hnorm (y : ℝ) : (∫ p, ‖F (p, y) ^ q‖ ∂μ) = ∫ p, F (p, y) ^ q ∂μ := by
    apply integral_congr_ae
    filter_upwards [hFp] with p hp
    exact Real.norm_of_nonneg (Real.rpow_nonneg (hp y).le q)
  -- Fubini gives the mixed power required by Jensen.
  have hpower : Integrable (fun v => F v ^ q) (μ.prod ν) := by
    apply (integrable_prod_iff' (hFm.pow_const q).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun y => (hsection y).1, ?_⟩
    apply (hexp.1.const_mul C).mono'
      (hFm.pow_const q).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (integral_nonneg fun p => norm_nonneg _), hnorm y]
    exact (hsection y).2
  -- The Brownian-start solution identifies its endpoint with the heat mixture.
  have hmean : ∀ᵐ p ∂μ, Integrable (fun y => F (p, y)) ν ∧
      0 < brownianStartValue 0 (V p) 1 (by norm_num) 0 ∧
      brownianStartValue 0 (V p) 1 (by norm_num) 0 = ∫ y, F (p, y) ∂ν := by
    filter_upwards [hV] with p hp
    have hv := brownianStartValue_solution (Z p.1) p.2 lam 0 (V p) hp 1 (by norm_num) 0
    have heq : (fun y => GreensCDRP.heat 1 (0 - y) * F (p, y)) =
        (fun y => GreensCDRP.greenFunction (Z p.1) 1 0 y 1 0 (by norm_num) *
          (brownianTiltFamily p.2 lam).1 y) := by
      funext y
      change GreensCDRP.heat 1 (0 - y) *
        (Z p.1 (⟨(0, y, 1, 0), by change (0 : ℝ) ≤ 1; norm_num⟩, 1) * Real.exp (p.2 y + lam * y)) =
        (GreensCDRP.heat (1 - 0) (0 - y) * Z p.1 (⟨(0, y, 1, 0), by change (0 : ℝ) ≤ 1; norm_num⟩, 1)) *
          Real.exp (p.2 y + lam * y)
      simp only [sub_zero]
      ring
    have hi : Integrable (fun y => F (p, y)) ν :=
      (StationaryMean.integrable_gaussian_iff_heat 1 (by norm_num) 0 _).mpr (heq ▸ hv.2.2.2.1)
    refine ⟨hi, (V p).2 _, ?_⟩
    rw [StationaryMean.integral_gaussian_eq_heat 1 (by norm_num) 0 _ hi, heq]
    exact hv.2.2.2.2.2.2
  have hYm : Measurable (fun p => brownianStartValue 0 (V p) 1 (by norm_num) 0) :=
    (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp hVm)
  -- Jensen transfers mixed-power integrability to the endpoint.
  exact (StationaryMean.integrable_rpow_mixture μ ν F _ hYm.aemeasurable q hq
    hmean (hFp.mono fun _ hp => ae_of_all _ hp) hpower).1


private theorem drifted_unit_log_memLp
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample Ω → BrownianStartSolution) (hVm : Measurable V)
    (lam : ℝ) (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (V p)) :
    MemLp (fun p => Real.log (brownianStartValue 0 (V p) 1 (by norm_num) 0)) 4 (P.prod BM) := by
  have hp := drifted_unit_power_integrable P W hW Z hZ BM hBM V hVm lam 4 (Or.inr (by norm_num)) hV
  have hn := drifted_unit_power_integrable P W hW Z hZ BM hBM V hVm lam (-4) (Or.inl (by norm_num)) hV
  have hm := measurable_brownian_start_log_value V hVm 0 1 (by norm_num) 0
  -- Positive and inverse powers bound the fourth power of the log.
  have hi : Integrable (fun p => ‖Real.log (brownianStartValue 0 (V p) 1 (by norm_num) 0)‖ ^ (4 : ℝ))
      (P.prod BM) := by
    apply (hp.add hn).mono' (hm.norm.pow_const (4 : ℝ)).aestronglyMeasurable
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hz : 0 < brownianStartValue 0 (V p) 1 (by norm_num) 0 := (V p).2 _
    simpa only [Real.norm_eq_abs, Pi.add_apply] using
      KPZInvariance.abs_log_rpow_le_rpow_add_rpow_neg hz (by norm_num : (0 : ℝ) ≤ 4)
  exact (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by norm_num)).mp (by simpa using hi)

/-- The unit temporal edge of the constructed dense cocycle has a fourth moment,
from `cesaro_limit_map_futurePair` and the Green power bounds (KE39, lm:Bus54). -/
theorem cesaro_dense_temporal_edge_memLp_four
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    @MemLp (ExtendedSpace HermiteSobolev.HDual D) ℝ (extendedSigma ν) _ _
      (fun p => extendedBusemann p lam ((0, 0), (1, 0))) 4 (extendedProbability ν) := by
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure P.1 := P.property.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  -- Use the measurable Brownian-start choice, identified by uniqueness.
  obtain ⟨V, hVm, hV⟩ := exists_measurable_brownian_start_family_provider P.1 W hW Z hZ BM hBM
  have hVm0 : Measurable (V (0, lam)) := hVm.comp (measurable_const.prodMk measurable_id)
  have heq : U (0, lam) =ᵐ[P.1.prod BM] V (0, lam) := by
    filter_upwards [hU 0 lam, hV 0 lam,
      brownian_start_solution_existsUnique_provider P.1 W hW Z hZ BM hBM] with p hp hq hu
    exact (hu 0 lam).unique hp hq
  have hmoment := drifted_unit_log_memLp P.1 W hW Z hZ BM hBM (V (0, lam)) hVm0 lam (hV 0 lam)
  -- Evaluate the terminal-start future pair at the two literal endpoints.
  let E : FutureGreenCocycle 0 → ℝ := fun a =>
    a.2 ((⟨0, le_rfl⟩, 0), (⟨1, by norm_num⟩, 0))
  have hE : Measurable E := (ContinuousMap.measurable_eval _).comp measurable_snd
  have hg : Measurable (fun ω => brownianFutureGreen (Z ω) 0) :=
    (measurable_futureGreen_noiseSigma P.1 W Z hZ 0).mono
      (GreensCDRP.noiseSigma_le P.1 W hW.1 _ _ _) le_rfl
  have hrestrict : Measurable (fun p : ExtendedSpace HermiteSobolev.HDual D =>
      (extendedFutureRestriction D 0 p).2 lam) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    change Measurable (fun p : ExtendedSpace HermiteSobolev.HDual D =>
      p.2 lam ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)))
    exact (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply lam).comp measurable_snd)
  have hp : Measurable (extendedFuturePair Z 0 lam) :=
    (hg.comp measurable_fst).prodMk hrestrict
  have hf : AEMeasurable (fun p : BrownianStartSample HermiteSobolev.HDual =>
      (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (U (0, lam) p))) (P.1.prod BM) := by
    have hv : Measurable (fun p : BrownianStartSample HermiteSobolev.HDual =>
        (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (V (0, lam) p))) := by
      apply (hg.comp measurable_fst).prodMk
      apply ContinuousMap.measurable_iff_eval.mpr
      intro q
      change Measurable (fun p => Real.log (brownianStartValue 0 (V (0, lam) p) q.2.1 (le_rfl.trans q.2.1.2) q.2.2) -
        Real.log (brownianStartValue 0 (V (0, lam) p) q.1.1 (le_rfl.trans q.1.1.2) q.1.2))
      exact (measurable_brownian_start_log_value _ hVm0 _ _ _ _).sub
        (measurable_brownian_start_log_value _ hVm0 _ _ _ _)
    apply hv.aemeasurable.congr
    filter_upwards [heq] with p hp
    rw [hp]
  have hlaw : IdentDistrib (extendedFuturePair Z 0 lam)
      (fun p : BrownianStartSample HermiteSobolev.HDual =>
        (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (U (0, lam) p))) ν (P.1.prod BM) :=
    ⟨hp.aemeasurable, hf, cesaro_limit_map_futurePair ι P W hW Z hZ BM hBM D 0 U (hU)
      (hreadout 0) (hkernel 0) ν S hS (hweak 0) lam⟩
  have hread := hlaw.comp hE
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  -- The initial logarithm vanishes because the Brownian path starts at zero.
  have hzero : ∀ᵐ p ∂P.1.prod BM, p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := P.1) (ν := BM)).ae hb.aemeasurable_and_zero_provider.2
  have htarget : (fun p : BrownianStartSample HermiteSobolev.HDual => E
      (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (U (0, lam) p))) =ᵐ[P.1.prod BM]
      (fun p => Real.log (brownianStartValue 0 (V (0, lam) p) 1 (by norm_num) 0)) := by
    filter_upwards [heq, hV 0 lam, hzero] with p hp hv hz
    simp only [E, finiteStartIncrements, ContinuousMap.coe_mk, hp]
    have hinit : brownianStartValue 0 (V (0, lam) p) 0 le_rfl 0 = 1 := by
      simp only [brownianStartValue, sub_self]
      rw [hv.1 0]
      change Real.exp (p.2 0 + (lam : ℝ) * 0) = 1
      rw [hz]
      simp
    rw [hinit, Real.log_one, sub_zero]
  -- Completion preserves the law of the measurable endpoint readout.
  have hc := identDistrib_completion_source ν (IdentDistrib.refl hread.aemeasurable_fst)
  have hmap := (map_completion_of_aemeasurable ν hread.aemeasurable_fst).trans hread.map_eq
  have hmeas := hread.aemeasurable_snd
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hcomplete : IdentDistrib (E ∘ extendedFuturePair Z 0 lam)
      (E ∘ fun p : BrownianStartSample HermiteSobolev.HDual =>
        (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (U (0, lam) p)))
      (extendedProbability ν) (P.1.prod BM) := ⟨hc.aemeasurable_fst, hmeas, hmap⟩
  exact hcomplete.memLp_iff.mpr (hmoment.ae_eq htarget.symm)

end KPZErgodicity

end
