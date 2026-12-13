module

public import KPZErgodicity.Main.Green.StationaryDriftHeight
public import KPZErgodicity.Main.Shape.CesaroTemporalEdgeMean
public import KPZErgodicity.Main.Shape.CesaroTemporalDriftConstant
public import PathLaws.StochasticIntegral.ExplicitDensityProductAux

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- The independent Brownian restart has the calibrated long-time tilted height
from `stationary_brownian_start_drift_height_L1` and `stationary_brownian_mean_provider`
(`a_mu`, KE40). -/
theorem stationary_brownian_start_calibrated_drift_height_L1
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
    (∀ n : ℕ, Integrable (fun p => |Real.log (brownianStartValue 0 (V p)
      ((n + 1 : ℕ) : ℝ) (by positivity) 0) / ((n + 1 : ℕ) : ℝ) -
      (-1 / 24 + lam ^ 2 / 2)|) (P.1.prod BM)) ∧
    Tendsto (fun n : ℕ => ∫ p, |Real.log (brownianStartValue 0 (V p)
      ((n + 1 : ℕ) : ℝ) (by positivity) 0) / ((n + 1 : ℕ) : ℝ) -
      (-1 / 24 + lam ^ 2 / 2)| ∂P.1.prod BM) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Calibrate the zero-slope time-one increment using the Brownian pin (KE40).
  obtain ⟨Vzero, hVm, hVz, hm⟩ := stationary_brownian_mean_provider P.1 W hW Z hZ BM hBM
  have hpin := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    BM (fun B => B) 1 0 hBM).2
  have hzero : ∀ᵐ p ∂P.1.prod BM,
      Real.log (brownianStartValue 0 (Vzero p) 0 (by positivity) 0) = 0 := by
    filter_upwards [hVz, (Measure.quasiMeasurePreserving_snd (μ := P.1) (ν := BM)).ae hpin] with p hp hb
    rw [brownian_start_initial_height (Z p.1) p.2 0 0 (Vzero p) hp 0, hb, mul_zero, add_zero]
  have ha : (∫ p, (Real.log (brownianStartValue 0 (Vzero p) 1 (by positivity) 0) -
      Real.log (brownianStartValue 0 (Vzero p) 0 (by positivity) 0)) ∂P.1.prod BM) = -1 / 24 := by
    calc
      _ = ∫ p, Real.log (brownianStartValue 0 (Vzero p) 1 (by positivity) 0) ∂P.1.prod BM := by
        apply integral_congr_ae
        filter_upwards [hzero] with p hp
        rw [hp, sub_zero]
      _ = _ := by simpa using (hm ⟨1, by norm_num⟩).2
  -- Apply long-time shear at the fixed origin with the original tilted solution.
  have h := stationary_brownian_start_drift_height_L1 ι U R P W hW hrecall Z hZ BM hBM
    Vzero hVm hVz lam (fun _ => 0) (fun _ => 0) (fun _ => V) (fun _ => V)
    (fun _ => hV) (fun _ => hV) 0 le_rfl (Filter.Eventually.of_forall (by intro n; simp))
  simpa only [ha, zero_add, mul_zero, zero_div, add_zero] using h.2


/-- The completed CDRP Cesàro temporal increments have the calibrated mean
absolute error of the Brownian restart (`a_mu`, KE40), by
`cesaro_limit_map_futurePair` and `stationary_brownian_start_calibrated_drift_height_L1`. -/
theorem cesaro_temporal_increment_error_L1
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
    (∀ n : ℕ, Integrable (fun p => |(((n + 1 : ℕ) : ℝ)⁻¹ *
      extendedBusemann p lam ((0, 0), (n + 1, 0))) -
      (-1 / 24 + (lam : ℝ) ^ 2 / 2)|) (extendedProbability ν)) ∧
    Tendsto (fun n : ℕ => ∫ p, |(((n + 1 : ℕ) : ℝ)⁻¹ *
      extendedBusemann p lam ((0, 0), (n + 1, 0))) -
      (-1 / 24 + (lam : ℝ) ^ 2 / 2)| ∂extendedProbability ν) atTop (𝓝 0) := by
  obtain ⟨V, hreadout, hkernel, hV, Sseq, hprob, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure P.1 := P.property.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  -- The same future-pair law supplies all positive-time evaluations (KE40).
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
  have hpin := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    BM (fun B => B) 1 0 hBM).2
  have hzero : ∀ᵐ p ∂P.1.prod BM,
      Real.log (brownianStartValue 0 (V (0, lam) p) 0 (by positivity) 0) = 0 := by
    filter_upwards [hV 0 lam, (Measure.quasiMeasurePreserving_snd (μ := P.1) (ν := BM)).ae hpin] with p hp hB
    rw [brownian_start_initial_height (Z p.1) p.2 lam 0 (V (0, lam) p) hp 0, hB, mul_zero, add_zero]
  have hraw (n : ℕ) : IdentDistrib
      (fun p => extendedBusemann p lam ((0, 0), (n + 1, 0)))
      (fun p => Real.log (brownianStartValue 0 (V (0, lam) p) ((n + 1 : ℕ) : ℝ) (by positivity) 0))
      ν (P.1.prod BM) := by
    let q : (Set.Ici (0 : ℝ) × ℝ) × (Set.Ici (0 : ℝ) × ℝ) :=
      ((⟨0, le_rfl⟩, 0), (⟨((n + 1 : ℕ) : ℝ), by show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ); positivity⟩, 0))
    have hread := hp.comp ((ContinuousMap.measurable_eval q).comp measurable_snd)
    have hread' : IdentDistrib (fun p => extendedBusemann p lam ((0, 0), (n + 1, 0)))
        (((fun f => f q) ∘ Prod.snd) ∘ (fun p =>
          (brownianFutureGreen (Z p.1) 0, finiteStartIncrements 0 0 le_rfl (V (0, lam) p))))
        ν (P.1.prod BM) := by
      simpa only [q, Nat.cast_add, Nat.cast_one, extendedFuturePair, extendedFutureRestriction, extendedBusemann, Function.comp_def, ContinuousMap.coe_mk] using hread
    apply hread'.trans
    apply IdentDistrib.of_ae_eq hread'.aemeasurable_snd
    filter_upwards [hzero] with p hz
    change Real.log (brownianStartValue 0 (V (0, lam) p) ((n + 1 : ℕ) : ℝ) (by positivity) 0) -
      Real.log (brownianStartValue 0 (V (0, lam) p) 0 (by positivity) 0) = _
    rw [hz, sub_zero]
  -- Completion preserves each readout law; apply the common error map.
  have hmap (n : ℕ) := (map_completion_of_aemeasurable ν (hraw n).aemeasurable_fst).trans (hraw n).map_eq
  have hcomp (n : ℕ) := identDistrib_completion_source ν (IdentDistrib.refl (hraw n).aemeasurable_fst)
  have hright (n : ℕ) := (hraw n).aemeasurable_snd
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hfinal (n : ℕ) : @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) _ ℝ (extendedSigma ν) _ _
      (fun p => extendedBusemann p lam ((0, 0), (n + 1, 0)))
      (fun p => Real.log (brownianStartValue 0 (V (0, lam) p) ((n + 1 : ℕ) : ℝ) (by positivity) 0))
      (extendedProbability ν) (P.1.prod BM) := ⟨(hcomp n).aemeasurable_fst, hright n, hmap n⟩
  have herr (n : ℕ) := (hfinal n).comp
    (((measurable_const.mul measurable_id).sub measurable_const).abs :
      Measurable (fun x : ℝ => |(((n + 1 : ℕ) : ℝ)⁻¹ * x) - (-1 / 24 + (lam : ℝ) ^ 2 / 2)|))
  have hcal := stationary_brownian_start_calibrated_drift_height_L1 ι U R P W hW hrecall Z hZ BM hBM
    lam (V (0, lam)) (hV 0 lam)
  constructor
  · intro n
    apply (herr n).integrable_iff.mpr
    simpa only [Function.comp_def, Pi.mul_apply, Pi.sub_apply, id_eq, div_eq_inv_mul, mul_comm] using hcal.1 n
  · have he (n : ℕ) := (herr n).integral_eq
    simp only [Function.comp_def, Pi.mul_apply, Pi.sub_apply, id_eq] at he
    simp only [div_eq_inv_mul, mul_comm] at hcal he ⊢
    simpa only [he] using hcal.2


/-- The completed CDRP Cesàro temporal increments converge in measure to the
calibrated drift by `cesaro_temporal_increment_error_L1` (`a_mu`, KE40). -/
theorem cesaro_temporal_increment_tendstoInMeasure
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
    TendstoInMeasure (extendedProbability ν) (fun n p =>
      ((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((0, 0), (n + 1, 0)))
      atTop (fun _ => -1 / 24 + (lam : ℝ) ^ 2 / 2) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  -- Vanishing mean absolute error gives convergence in probability (KE40).
  have h := cesaro_temporal_increment_error_L1 ι U R P W hW hrecall Z hZ BM hBM D ν hconstructed lam
  have hm := PathLaws.tendstoInMeasure_zero_of_integral_norm h.1
    (by simpa only [Real.norm_eq_abs, abs_abs] using h.2)
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  have ht := tendstoInMeasure_iff_norm.mp hm ε hε
  simpa only [Real.norm_eq_abs, sub_zero, abs_abs] using ht

/-- The CDRP temporal invariant conditional expectation is the calibrated
constant, by `cesaro_temporal_increment_condExp_limit` and
`cesaro_temporal_increment_tendstoInMeasure` (`a_mu`, KE40). -/
theorem cesaro_temporal_increment_condExp_eq_drift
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
    ∀ᵐ p ∂extendedProbability ν,
      (extendedProbability ν)[(fun p => extendedBusemann p lam ((0, 0), (1, 0))) |
        MeasurableSpace.invariants (extendedTranslation R D 1 0)] p =
        (lam : ℝ) ^ 2 / 2 - 1 / 24 := by
  have heval (q : (ℝ × ℝ) × (ℝ × ℝ)) :
      Measurable (fun p : ExtendedSpace HermiteSobolev.HDual D => extendedBusemann p lam q) :=
    (ContinuousMap.measurable_eval q).comp ((measurable_pi_apply lam).comp measurable_snd)
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨V, hr, hk, hV, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  -- The measurable increments have the Birkhoff almost-sure limit (a_mu).
  have hf (n : ℕ) : Measurable (fun p : ExtendedSpace HermiteSobolev.HDual D =>
      ((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((0, 0), (n + 1, 0))) := by
    apply measurable_const.mul
    exact fun s hs => ((heval _) hs).nullMeasurableSet
  have hae := cesaro_temporal_increment_condExp_limit ι U R P W hW hrecall Z hZ BM hBM D ν
    ⟨V, hr, hk, hV, S, hprob, hS, hw⟩ lam
  have hbir := tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable) hae
  -- Uniqueness of probability limits identifies the conditional expectation (KE40).
  have heq := tendstoInMeasure_ae_unique hbir
    (cesaro_temporal_increment_tendstoInMeasure ι U R P W hW hrecall Z hZ BM hBM D ν
      ⟨V, hr, hk, hV, S, hprob, hS, hw⟩ lam)
  filter_upwards [heq] with p hp
  linarith

end KPZErgodicity

end
