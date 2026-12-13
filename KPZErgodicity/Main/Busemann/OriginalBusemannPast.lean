module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.OriginalPastNoise
public import KPZErgodicity.Frozen.Main.Busemann.OriginalFutureNoise
public import KPZErgodicity.Frozen.Main.Busemann.BusemannPastSigma
public import KPZErgodicity.Main.GreenReconstruction.GreenSignedFamily
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import GreensCDRP.Noise.BandIndep
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

private noncomputable abbrev strictPastNoise (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual) (T : ℝ) :=
  ⨆ a : Set.Iio T, @GreensCDRP.noiseSigma _ (HermiteSobolev.completedSigma P)
    (HermiteSobolev.completedMeasure P) W ⊥ a.1 (EReal.bot_lt_coe a.1)

private theorem null_le_strictPastNoise (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual) (T : ℝ) :
    @GreensCDRP.nullSigmaAlgebra _ (HermiteSobolev.completedSigma P)
      (HermiteSobolev.completedMeasure P) ≤ strictPastNoise P W T := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let a : Set.Iio T := ⟨T - 1, by simp only [Set.mem_Iio]; linarith⟩
  exact (GreensCDRP.nullSigmaAlgebra_le_noiseSigma
    (HermiteSobolev.completedMeasure P) W ⊥ a.1 _).trans (le_iSup_of_le a le_rfl)

private theorem completed_measurable_busemann_eval
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann P W Z B)
    (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    Measurable[HermiteSobolev.completedSigma P] (fun ω => B ω lam sig q) := by
  have hc : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b lam sig) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le lam (le_iSup_of_le sig le_rfl))
  exact (ContinuousMap.measurable_eval q).comp (hc.comp hB.1)

private theorem measurable_strictPast_rational_ratio
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (T : ℝ) (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ))
    (hs : (q.1.1 : ℝ) < T) (ht : (q.2.1 : ℝ) < T) (n : ℕ) :
    Measurable[strictPastNoise P W T]
      (fun ω => countableGreenRatio lam q n (countableGreenReadout (Z ω))) := by
  classical
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  -- The finite prefix uses the guarded constant; genuine ratios use their two time bands.
  unfold countableGreenRatio
  split_ifs with hg
  · obtain ⟨a, ha, haT⟩ := exists_between (max_lt hs ht)
    have hsa : (q.1.1 : ℝ) < a := (le_max_left _ _).trans_lt ha
    have hta : (q.2.1 : ℝ) < a := (le_max_right _ _).trans_lt ha
    have hread (p : ℚ × ℚ) (hp : -((n : ℚ) + 1) < p.1) (hpa : (p.1 : ℝ) < a) :
        Measurable[strictPastNoise P W T] (fun ω => countableGreenReadout (Z ω)
          ⟨((-((n : ℚ) + 1), lam * ((n : ℚ) + 1)), p), hp⟩) := by
      have htime : (-((n : ℚ) + 1) : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp
      have hm := GreensCDRP.measurable_noiseSigma_rnField_apply
        (HermiteSobolev.completedMeasure P) W Z
        hZc
        (-((n : ℚ) + 1)) (lam * ((n : ℚ) + 1)) p.1 p.2 1 htime
      have hle := (GreensCDRP.noiseSigma_mono (HermiteSobolev.completedMeasure P) W
        (EReal.coe_lt_coe_iff.mpr htime) (EReal.bot_lt_coe a) bot_le
        (EReal.coe_le_coe_iff.mpr hpa.le)).trans
          (le_iSup (fun a : Set.Iio T => @GreensCDRP.noiseSigma _
            (HermiteSobolev.completedSigma P) (HermiteSobolev.completedMeasure P)
            W ⊥ a.1 (EReal.bot_lt_coe a.1)) ⟨a, haT⟩)
      have hc : Measurable[strictPastNoise P W T] (fun _ : HermiteSobolev.HDual =>
        GreensCDRP.heat ((p.1 : ℝ) - (-((n : ℚ) + 1) : ℝ))
          ((p.2 : ℝ) - (lam * ((n : ℚ) + 1) : ℝ))) := measurable_const
      simpa only [countableGreenReadout, AppendixC.green, GreensCDRP.sheGreen,
        GreensCDRP.greenFunction, GreensCDRP.normalizedGreen, ContinuousMap.coe_mk,
        Pi.mul_def, Rat.cast_neg, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_one, Rat.cast_mul] using hc.mul (hm.mono hle le_rfl)
    exact (hread q.2 hg.2 hta).div (hread q.1 hg.1 hsa)
  · exact measurable_const

private theorem measurable_strictPast_rational_eval
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann P W Z B)
    (T : ℝ) (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ))
    (hs : (q.1.1 : ℝ) < T) (ht : (q.2.1 : ℝ) < T) :
    Measurable[strictPastNoise P W T]
      (fun ω => B ω (lam : ℝ) .minus (rationalCocycleEndpoint q)) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  -- Reconstruct exp(B) from the actual eventual point-source witnesses.
  have hlim : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      Tendsto (fun n => countableGreenRatio lam q n (countableGreenReadout (Z ω)))
        atTop (𝓝 (Real.exp (B ω (lam : ℝ) .minus (rationalCocycleEndpoint q)))) := by
    filter_upwards [hB.2.2.2] with ω hω
    obtain ⟨v, hv, hvlim⟩ := hω.1 lam q
    apply hvlim.congr'
    filter_upwards [countableGreenRatio_eventually_eq (Z ω) lam q v hv] with n hn
    exact hn.symm
  -- The measurable limsup agrees with the positive exponential on this fixed coordinate.
  have hm : Measurable[strictPastNoise P W T] (fun ω =>
      Real.log (limsup (fun n => countableGreenRatio lam q n
        (countableGreenReadout (Z ω))) atTop)) :=
    Real.measurable_log.comp (Measurable.limsup
      (measurable_strictPast_rational_ratio P W Z hZ T lam q hs ht))
  apply GreensCDRP.measurable_of_ae_eq_of_nullSigmaAlgebra_le
    (HermiteSobolev.completedMeasure P) (null_le_strictPastNoise P W T) hm
    (completed_measurable_busemann_eval P W Z B hB _ _ _)
  filter_upwards [hlim] with ω hω
  rw [hω.limsup_eq, Real.log_exp]

private theorem measurable_strictPast_rational_slope
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann P W Z B)
    (T : ℝ) (lam : ℚ) (q : (ℝ × ℝ) × (ℝ × ℝ))
    (hs : q.1.1 ≤ T) (ht : q.2.1 ≤ T) :
    Measurable[strictPastNoise P W T] (fun ω => B ω (lam : ℝ) .minus q) := by
  -- Approximate both times strictly from below, including endpoints at T.
  let u : ℕ → (ℚ × ℚ) × (ℚ × ℚ) := fun n =>
    ((greenSignedApprox .minus n q.1.1, greenSignedApprox .minus n q.1.2),
      (greenSignedApprox .minus n q.2.1, greenSignedApprox .minus n q.2.2))
  have hu (r : ℝ) : Tendsto (fun n => (greenSignedApprox .minus n r : ℝ))
      atTop (𝓝 r) :=
    (tendsto_greenSignedApprox r .minus).mono_right nhdsWithin_le_nhds
  have hq : Tendsto (fun n => rationalCocycleEndpoint (u n)) atTop (𝓝 q) :=
    ((hu q.1.1).prodMk_nhds (hu q.1.2)).prodMk_nhds
      ((hu q.2.1).prodMk_nhds (hu q.2.2))
  let : MeasurableSpace HermiteSobolev.HDual := strictPastNoise P W T
  apply measurable_of_tendsto_metrizable (f := fun n ω =>
    B ω (lam : ℝ) .minus (rationalCocycleEndpoint (u n)))
    (fun n => measurable_strictPast_rational_eval P W Z hZ B hB T lam (u n)
      ((greenSignedApprox_minus_lt n q.1.1).trans_le hs)
      ((greenSignedApprox_minus_lt n q.2.1).trans_le ht))
  exact tendsto_pi_nhds.mpr fun ω => ((B ω (lam : ℝ) .minus).continuous.tendsto q).comp hq

private theorem measurable_strictPast_eval
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann P W Z B)
    (T lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ))
    (hs : q.1.1 ≤ T) (ht : q.2.1 ≤ T) :
    Measurable[strictPastNoise P W T] (fun ω => B ω lam sig q) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  -- Each fixed signed coordinate is the one-sided limit of rational-minus coordinates.
  have hlim : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      Tendsto (fun n => B ω (greenSignedApprox sig n lam : ℝ) .minus q)
        atTop (𝓝 (B ω lam sig q)) := by
    filter_upwards [hB.2.2.2] with ω hω
    have hsub : Tendsto (fun n => (⟨(greenSignedApprox sig n lam : ℝ),
        ⟨greenSignedApprox sig n lam, rfl⟩⟩ : DenseSlopeIndex rationalBusemannSlopes))
        atTop (Filter.comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (match sig with | .minus => 𝓝[<] lam | .plus => 𝓝[>] lam)) :=
      tendsto_comap_iff.mpr (tendsto_greenSignedApprox lam sig)
    cases sig with
    | minus => exact (hω.2 lam .minus q).comp hsub
    | plus => exact (hω.2 lam .plus q).comp hsub
  have hm : Measurable[strictPastNoise P W T] (fun ω =>
      limsup (fun n => B ω (greenSignedApprox sig n lam : ℝ) .minus q) atTop) :=
    Measurable.limsup (fun n => measurable_strictPast_rational_slope
      P W Z hZ B hB T (greenSignedApprox sig n lam) q hs ht)
  apply GreensCDRP.measurable_of_ae_eq_of_nullSigmaAlgebra_le
    (HermiteSobolev.completedMeasure P) (null_le_strictPastNoise P W T) hm
    (completed_measurable_busemann_eval P W Z B hB lam sig q)
  filter_upwards [hlim] with ω hω
  exact hω.limsup_eq.symm

private theorem busemannPastSigma_le_strictPastNoise
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann P W Z B)
    (T : ℝ) : busemannPastSigma B T ≤ strictPastNoise P W T := by
  -- The Borel sigma algebra of continuous maps is generated by countable evaluations.
  refine iSup₂_le fun lam sig => ?_
  rw [← measurable_iff_comap_le]
  let : MeasurableSpace HermiteSobolev.HDual := strictPastNoise P W T
  have : LocallyCompactSpace (Set.Iic T) := isClosed_Iic.locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  exact measurable_strictPast_eval P W Z hZ B hB T lam sig
    ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)) q.1.1.2 q.2.1.2

private theorem strictPastNoise_le_originalPastNoise
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (T : ℝ) : strictPastNoise P W T ≤ originalPastNoise P W T := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  refine iSup_le fun a => le_iInf fun b => le_iInf fun hb => ?_
  exact GreensCDRP.noiseSigma_mono (HermiteSobolev.completedMeasure P) W
    (EReal.bot_lt_coe a.1) (EReal.bot_lt_coe b) le_rfl
    (EReal.coe_le_coe_iff.mpr (a.2.le.trans hb.le))

private theorem strictPastNoise_indep_originalFutureNoise
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual) (hW : GreensCDRP.IsWhiteNoise P W)
    (T : ℝ) : Indep (strictPastNoise P W T) (originalFutureNoise P W T)
      (HermiteSobolev.completedMeasure P) := by
  have hWc := GreensCDRP.isWhiteNoise_completion hW
  have hPc : @IsProbabilityMeasure _ (HermiteSobolev.completedSigma P)
      (HermiteSobolev.completedMeasure P) := by
    change @IsProbabilityMeasure (NullMeasurableSpace HermiteSobolev.HDual P) _ P.completion
    exact ⟨(Measure.completion_apply P Set.univ).trans (measure_univ)⟩
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  have : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) := hPc
  have hfuture (a : Set.Iio T) : originalFutureNoise P W T ≤
      GreensCDRP.noiseSigma (HermiteSobolev.completedMeasure P) W a.1 ⊤
        (EReal.coe_lt_top a.1) :=
    iInf_le_of_le a.1 (iInf_le_of_le a.2 le_rfl)
  -- At each strict earlier cut, the future infimum lies below its adjacent future band.
  have hind (a : Set.Iio T) : Indep
      (GreensCDRP.noiseSigma (HermiteSobolev.completedMeasure P) W ⊥ a.1
        (EReal.bot_lt_coe a.1)) (originalFutureNoise P W T)
      (HermiteSobolev.completedMeasure P) :=
    indep_of_indep_of_le_right (GreensCDRP.indep_noiseSigma_noiseSigma_top
      (HermiteSobolev.completedMeasure P) W hWc ⊥ a.1 (EReal.bot_lt_coe a.1)) (hfuture a)
  have hband (a : Set.Iio T) :
      GreensCDRP.noiseSigma (HermiteSobolev.completedMeasure P) W ⊥ a.1
        (EReal.bot_lt_coe a.1) ≤ HermiteSobolev.completedSigma P :=
    GreensCDRP.noiseSigma_le (HermiteSobolev.completedMeasure P) W hWc.1 _ _ _
  have hfuture_le : originalFutureNoise P W T ≤ HermiteSobolev.completedSigma P := by
    let a : Set.Iio T := ⟨T - 1, by simp only [Set.mem_Iio]; linarith⟩
    exact (hfuture a).trans
      (GreensCDRP.noiseSigma_le (HermiteSobolev.completedMeasure P) W hWc.1 _ _ _)
  -- The earlier past bands are directed by the maximum of their two cuts.
  have hdir : Directed (· ≤ ·) (fun a : Set.Iio T =>
      GreensCDRP.noiseSigma (HermiteSobolev.completedMeasure P) W ⊥ a.1
        (EReal.bot_lt_coe a.1)) := by
    intro a b
    refine ⟨⟨max a.1 b.1, max_lt a.2 b.2⟩, ?_, ?_⟩
    · exact GreensCDRP.noiseSigma_mono (HermiteSobolev.completedMeasure P) W
        _ _ le_rfl (EReal.coe_le_coe_iff.mpr (le_max_left a.1 b.1))
    · exact GreensCDRP.noiseSigma_mono (HermiteSobolev.completedMeasure P) W
        _ _ le_rfl (EReal.coe_le_coe_iff.mpr (le_max_right a.1 b.1))
  exact indep_iSup_of_directed_le hind hband hfuture_le hdir

/-- Past measurability and future independence of the original Busemann field
(`busemann-past-noise`). Uses `GreensCDRP.measurable_noiseSigma_rnField_apply`,
`GreensCDRP.measurable_of_ae_eq_of_nullSigmaAlgebra_le`, `tendsto_greenSignedApprox`,
`GreensCDRP.indep_noiseSigma_noiseSigma_top` and
`ProbabilityTheory.indep_iSup_of_directed_le`. -/
theorem original_busemann_past_noise
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∀ T : ℝ, busemannPastSigma B T ≤ originalPastNoise P.1 W T ∧
      Indep (busemannPastSigma B T) (originalFutureNoise P.1 W T)
        (HermiteSobolev.completedMeasure P.1) := by
  have : IsProbabilityMeasure P.1 := P.2.1
  intro T
  have hBpast := busemannPastSigma_le_strictPastNoise P.1 W Z hZ B hB T
  exact ⟨hBpast.trans (strictPastNoise_le_originalPastNoise P.1 W T),
    indep_of_indep_of_le_left (strictPastNoise_indep_originalFutureNoise P.1 W hW T) hBpast⟩

end KPZErgodicity

end
