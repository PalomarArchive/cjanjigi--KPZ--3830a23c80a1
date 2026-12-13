module

public import KPZErgodicity.Main.GreenReconstruction.ExtendedBusemannPullback
public import KPZErgodicity.Main.Provider.ExtendedLaw.ExistsExtendedProbabilityLaw
public import KPZErgodicity.Main.Provider.ExtendedBusemann.ExistsSignedBusemannExtension
public import KPZErgodicity.Main.Provider.ExtendedPointLimit.ExtendedPointRatioLimit
public import HermiteSobolev.Symmetry.L2Actions
public import HermiteSobolev.Symmetry.TestActions
public import PathLaws.Brownian.DriftedLawsExistence
public import KPZErgodicity.Main.Busemann.OriginalBusemannPast

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Original-noise Busemann properties: past-noise measurability and independence
(`main:Bus`), fixed-slope agreement and the spatial Brownian laws (`cor:what->w`),
and a simultaneous full-measure event of continuous, ordered, additive paths with
one-sided slope limits and recovery. -/
theorem original_busemann_properties_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    (∀ T : ℝ, busemannPastSigma B T ≤ originalPastNoise P.1 W T ∧
      Indep (busemannPastSigma B T) (originalFutureNoise P.1 W T)
        (HermiteSobolev.completedMeasure P.1)) ∧
    (∀ lam : ℝ, ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      lam ∈ equalSignDomain (B ω)) ∧
    (∀ (t lam : ℝ) (sig : BusemannSign) (BM : Measure C(ℝ, ℝ)),
      PathLaws.is_two_sided_brownian_with_drift (fun f => f) BM 1 0 →
      @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
        (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
        (fun ω => signedSpatialIncrements (B ω) lam sig t)
        (fun f => brownianSpatialIncrements f lam)
        (HermiteSobolev.completedMeasure P.1) BM) ∧
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      (∀ (lam : ℝ) (sig : BusemannSign),
        Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => B ω lam sig q)) ∧
      (∀ t x y mu lam : ℝ, x < y → mu < lam →
        B ω mu .minus ((t,x),(t,y)) ≤ B ω mu .plus ((t,x),(t,y)) ∧
        B ω mu .plus ((t,x),(t,y)) ≤ B ω lam .minus ((t,x),(t,y)) ∧
        B ω lam .minus ((t,x),(t,y)) ≤ B ω lam .plus ((t,x),(t,y)) ∧
        B ω mu .plus ((t,y),(t,x)) ≤ B ω mu .minus ((t,y),(t,x)) ∧
        B ω lam .minus ((t,y),(t,x)) ≤ B ω mu .plus ((t,y),(t,x)) ∧
        B ω lam .plus ((t,y),(t,x)) ≤ B ω lam .minus ((t,y),(t,x))) ∧
      (∀ (lam : ℝ) (sig : BusemannSign) (r x s y t z : ℝ),
        B ω lam sig ((r,x),(s,y)) + B ω lam sig ((s,y),(t,z)) =
          B ω lam sig ((r,x),(t,z))) ∧
      (∀ (s x t y lam : ℝ) (sig : BusemannSign),
        Tendsto (fun mu : ℝ => B ω mu sig ((s,x),(t,y))) (𝓝[<] lam)
          (𝓝 (B ω lam .minus ((s,x),(t,y)))) ∧
        Tendsto (fun mu : ℝ => B ω mu sig ((s,x),(t,y))) (𝓝[>] lam)
          (𝓝 (B ω lam .plus ((s,x),(t,y))))) ∧
      ∀ (r t s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
        let g := signedRecoveryIntegrand (Z ω) (B ω lam sig) s x r t y hrt
        Integrable g ∧ 0 < ∫ w, g w ∧
        Real.exp (B ω lam sig ((s,x),(t,y))) = ∫ w, g w :=
by
  classical
  -- Choose the canonical actions, rational slopes, and unit Brownian law.
  obtain ⟨v, hv, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
  let V : HermiteSobolev.L2Actions := ⟨v, hv⟩
  obtain ⟨r, hr, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι V
  let R : HermiteSobolev.TestActions ι V := ⟨r, hr⟩
  obtain ⟨BM, ⟨hBMprob, hBM⟩, hBMunique⟩ :=
    PathLaws.existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  let : IsProbabilityMeasure BM := hBMprob
  let D := rationalBusemannSlopes
  let : Countable D := (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense D := Rat.denseRange_cast
  -- Construct the completed Cesàro law and its signed extension.
  obtain ⟨U, hrout, hk, hU, ν, S, hν, hS, hprob, hweak, hbase, hcompleted,
    htrans, hindep, hpair, hspatial, herg⟩ :=
    exists_extended_probability_law_provider ι V R P W hW hrecall Z hZ BM hBM D hdense
  let : IsProbabilityMeasure ν := hν
  obtain ⟨F, _, hequal, hlaw, ⟨A, hAm, hAone, hA⟩, hag⟩ :=
    exists_signed_busemann_extension_provider ι V R P W hW hrecall Z hZ BM hBM D hdense ν
      ⟨U, hrout, hk, hU, S, hν, hS, hprob, hweak, hbase, hcompleted,
        htrans, hindep, hpair, hspatial, herg⟩
  have hAae : ∀ᵐ p ∂extendedProbability ν, p ∈ A := by
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    let : IsProbabilityMeasure (extendedProbability ν) :=
      ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
    exact (mem_ae_iff_prob_eq_one hAm).2 hAone
  have hF : is_dense_signed_extension ν F := by
    filter_upwards [hAae] with p hp
    intro lam sig q
    rcases q with ⟨⟨s, x⟩, ⟨t, y⟩⟩
    exact (hA p hp).1 lam sig s x t y
  have hces : is_cesaro_limit_law P BM D Z ν := ⟨U, hrout, hk, hU, S, hν, hS, hweak⟩
  have hpoint := extended_point_ratio_limit_provider ι P W hW hrecall Z hZ BM hBM D hdense ν hces F hF
  -- The point-ratio theorem identifies the extended and supplied fields.
  have heq := extended_busemann_eq_original_ae P.1 W Z B hB ν hcompleted F hF hag
    (fun a => hequal a) hpoint
  refine ⟨original_busemann_past_noise ι P W hW hrecall Z hZ B hB, ?_, ?_, ?_⟩
  · intro lam
    have hdesc := exists_fiber_witness_ae ν P.1 hbase _ ((hequal lam).and heq)
    filter_upwards [hdesc] with ω hω
    obtain ⟨c, hc, he⟩ := hω
    -- Equality of the extended and original fields transfers fixed-slope sign agreement.
    simpa only [extendedBase] using he ▸ hc
  · intro t lam sig BM' hBM'
    -- Uniqueness identifies the supplied Brownian law with BM, also after completed projection.
    let : IsProbabilityMeasure BM' := hBM'.2.1.isGaussianProcess.isProbabilityMeasure
    have hBM'eq : BM' = BM := hBMunique BM' ⟨inferInstance, hBM'⟩
    subst BM'
    exact original_spatial_law_of_extended P.1 W Z B hB ν hcompleted F heq BM t lam sig
      (hlaw t lam sig)
  · -- Descend the entire common event together with equality of the fields.
    have hdesc := exists_fiber_witness_ae ν P.1 hbase _ (hAae.and heq)
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    let : IsProbabilityMeasure P.1 := P.2.1
    let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
    obtain ⟨N, hN, hmN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hdesc)
    refine ⟨Nᶜ, hmN.compl, (prob_compl_eq_one_iff hmN).mpr hnull, ?_⟩
    intro ω hω
    have hw := not_not.mp (fun hn => hω (hN hn))
    obtain ⟨c, hc, he⟩ := hw
    have ha := hA (ω, c) hc
    change F (ω, c) = B ω at he
    rw [he] at ha
    have hcontinuous := fun lam sig => (B ω lam sig).continuous
    have horder := ha.2.2.2.2.2.2.1
    have hadditive := ha.2.2.2.2.2.2.2.1
    have hlimits := ha.2.2.2.2.2.2.2.2.1
    have hrecovery := ha.2.2.2.2.2.2.2.2.2
    exact ⟨hcontinuous, horder,
      (fun lam sig r x s y t z => hadditive lam sig r s t x y z), hlimits,
      (fun r t s x y lam sig hrt => hrecovery lam sig r s x t y hrt)⟩

end KPZErgodicity
end
