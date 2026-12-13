module

public import KPZErgodicity.Main.Provider.StationaryMean.StationaryBrownianMean
public import KPZErgodicity.Main.Green.StationaryTiltLaw
public import KPZErgodicity.Main.Green.StationaryMovingEndpoint
public import KPZErgodicity.Main.Busemann.CesaroDenseSpatialLaw
public import KPZErgodicity.Main.Busemann.CesaroLimitTranslation
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- The stationary Brownian-start height has its tilted first moment, by
`stationary_brownian_mean_provider`, `stationary_brownian_start_tilt_law`, and
`stationary_brownian_start_pinned_profile_law` (KE40). -/
theorem stationary_brownian_start_tilted_unit_mean
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam : ℝ) (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (V p)) :
    Integrable (fun p => Real.log (brownianStartValue 0 (V p) 1 (by norm_num) 0)) (P.1.prod BM) ∧
    (∫ p, Real.log (brownianStartValue 0 (V p) 1 (by norm_num) 0) ∂P.1.prod BM) =
      -1 / 24 + lam ^ 2 / 2 := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Choose the calibrated zero-slope solution and its origin mean.
  obtain ⟨Vzero, _, hVzero, hm⟩ := stationary_brownian_mean_provider P.1 W hW Z hZ BM hBM
  let t : Set.Ici (0 : ℝ) := ⟨1, by norm_num⟩
  have hbase := hm t
  -- The pinned spatial increment has the literal centered Brownian first moment.
  have hlaw := (stationary_brownian_start_pinned_profile_law P.1 W hW Z hZ BM hBM
    Vzero hVzero t).comp (ContinuousMap.measurable_eval lam)
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).2 hBM
  have hbm := ((PathLaws.isTwoSidedBrownianReal_iff_gaussian_provider.mp hb).2.1 lam)
  have hi := hlaw.integrable_iff.mpr hbm.1
  change Integrable (fun p => Real.log (brownianStartValue 0 (Vzero p) t t.2 lam) -
    Real.log (brownianStartValue 0 (Vzero p) t t.2 0)) (P.1.prod BM) at hi
  have he : (∫ p, Real.log (brownianStartValue 0 (Vzero p) t t.2 lam) -
      Real.log (brownianStartValue 0 (Vzero p) t t.2 0) ∂P.1.prod BM) = 0 :=
    hlaw.integral_eq.trans hbm.2
  have hpoint : Integrable (fun p => Real.log (brownianStartValue 0 (Vzero p) t t.2 lam)) (P.1.prod BM) := by
    convert hi.add hbase.1 using 1
    ext p
    simp only [Pi.add_apply]
    ring
  have hmean : (∫ p, Real.log (brownianStartValue 0 (Vzero p) t t.2 lam) ∂P.1.prod BM) = -1 / 24 := by
    rw [integral_sub hpoint hbase.1, hbase.2] at he
    dsimp [t] at he
    linarith
  -- Tilt at time one, and transport both integrability and the integral.
  have ht := stationary_brownian_start_tilt_law ι U R P W hW hrecall Z hZ BM hBM
    lam V Vzero hV hVzero t 0
  have ht' : Integrable (fun p => Real.log (brownianStartValue 0 (Vzero p) t t.2 lam) + lam ^ 2 / 2) (P.1.prod BM) := hpoint.add (integrable_const _)
  constructor
  · apply ht.integrable_iff.mpr
    simpa [t] using ht'
  · calc
      _ = ∫ p, (Real.log (brownianStartValue 0 (Vzero p) t t.2 lam) + lam ^ 2 / 2) ∂P.1.prod BM := by
        simpa [t] using ht.integral_eq
      _ = _ := by rw [integral_add hpoint (integrable_const _), hmean, integral_const]; simp

/-- The actual Cesàro temporal unit edge has the calibrated stationary mean,
by `cesaro_limit_map_futurePair`, `finite_start_joint_future_law_provider`, and
`stationary_brownian_start_tilted_unit_mean` (KE40). -/
theorem cesaro_temporal_unit_edge_mean
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    letI := extendedSigma ν
    Integrable
      (fun p => extendedBusemann p lam ((0, 0), (1, 0))) (extendedProbability ν) ∧
    (∫ p, extendedBusemann p lam ((0, 0), (1, 0)) ∂extendedProbability ν) =
      -1 / 24 + (lam : ℝ) ^ 2 / 2 := by
  obtain ⟨V, hreadout, hkernel, hV, Sseq, hprob, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure P.1 := P.property.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  -- Identify the actual time-zero future pair with the finite-start pair.
  have heq := cesaro_limit_map_futurePair ι P W hW Z hZ BM hBM D 0 V hV
    (hreadout 0) (hkernel 0) ν Sseq hS (hweak 0) lam
  have hj := finite_start_joint_future_law_provider P.1 W hW Z hZ BM hBM lam 0 0 le_rfl
    (fun p => V (0, lam) p) (fun p => V (0, lam) p) (hV 0 lam) (hV 0 lam)
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hc := continuous_extendedFutureRestriction D 0
  have hg : Measurable (fun ω => brownianFutureGreen (Z ω) 0) :=
    (measurable_futureGreen_noiseSigma P.1 W Z hZ 0).mono
      (GreensCDRP.noiseSigma_le P.1 W hW.1 _ _ _) le_rfl
  have hm : Measurable (extendedFuturePair Z 0 lam) :=
    (hg.comp measurable_fst).prodMk (((measurable_pi_apply lam).comp measurable_snd).comp hc.measurable)
  have hp := (IdentDistrib.mk hm.aemeasurable hj.aemeasurable_snd heq).trans hj.symm
  -- Read the temporal edge and remove the almost surely zero initial height.
  let q : (Set.Ici (0 : ℝ) × ℝ) × (Set.Ici (0 : ℝ) × ℝ) :=
    ((⟨0, le_rfl⟩, 0), (⟨1, by norm_num⟩, 0))
  have hread := hp.comp ((ContinuousMap.measurable_eval q).comp measurable_snd)
  have hpin := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    BM (fun B => B) 1 0 hBM).2
  have hzero : ∀ᵐ p ∂P.1.prod BM,
      Real.log (brownianStartValue 0 (V (0, lam) p) 0 (by norm_num) 0) = 0 := by
    filter_upwards [hV 0 lam, (Measure.quasiMeasurePreserving_snd (μ := P.1) (ν := BM)).ae hpin] with p hp hB
    rw [brownian_start_initial_height (Z p.1) p.2 lam 0 (V (0, lam) p) hp 0, hB, mul_zero, add_zero]
  have hraw : IdentDistrib (fun p => extendedBusemann p lam ((0, 0), (1, 0)))
      (fun p => Real.log (brownianStartValue 0 (V (0, lam) p) 1 (by norm_num) 0)) ν (P.1.prod BM) := by
    apply hread.trans
    apply IdentDistrib.of_ae_eq hread.aemeasurable_snd
    filter_upwards [hzero] with p hp
    change Real.log (brownianStartValue 0 (V (0, lam) p) 1 (by norm_num) 0) -
      Real.log (brownianStartValue 0 (V (0, lam) p) 0 (by norm_num) 0) = _
    rw [hp, sub_zero]
  -- Completion preserves the pushforward and hence both first-moment claims.
  have hcomp := identDistrib_completion_source ν (IdentDistrib.refl hraw.aemeasurable_fst)
  have hmap := (map_completion_of_aemeasurable ν hraw.aemeasurable_fst).trans hraw.map_eq
  have hright := hraw.aemeasurable_snd
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hfinal : @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) _ ℝ (extendedSigma ν) _ _
      (fun p => extendedBusemann p lam ((0, 0), (1, 0)))
      (fun p => Real.log (brownianStartValue 0 (V (0, lam) p) 1 (by norm_num) 0))
      (extendedProbability ν) (P.1.prod BM) := by
    refine ⟨hcomp.aemeasurable_fst, hright, ?_⟩
    exact hmap
  have hmean := stationary_brownian_start_tilted_unit_mean ι U R P W hW hrecall Z hZ BM hBM
    lam (V (0, lam)) (hV 0 lam)
  exact ⟨hfinal.integrable_iff.mpr hmean.1, hfinal.integral_eq.trans hmean.2⟩

end KPZErgodicity

end
