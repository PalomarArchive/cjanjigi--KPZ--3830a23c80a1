module

public import KPZInvariance.StateSpace.Slice
public import GreensCDRP.Noise.BandIndep
public import GreensCDRP.Noise.IndepSup
public import GreensCDRP.WalshChaos.RnFieldMeasurable
public import Mathlib.MeasureTheory.Integral.Prod
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.InitialPastSigma
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance



/-- The original future-noise vector is measurable when every white-noise
coordinate is measurable; [BI-7.4]. -/
theorem measurable_futureNoise {Ω : Type*} [MeasurableSpace Ω]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : ∀ h, Measurable (W h)) (t : ℝ) :
    Measurable (futureNoise W t) :=
  measurable_pi_iff.mpr (fun h => hW h.1)

/-- The future vector generates exactly the raw future band in [BI-7.4].
The target measurable space is the product sigma-algebra, including when the
test index set is uncountable. -/
theorem comap_futureNoise_provider {Ω : Type*} (W : GreensCDRP.SpaceTimeNoise Ω) (t : ℝ) :
    MeasurableSpace.comap (futureNoise W t) MeasurableSpace.pi =
      ⨆ h ∈ GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t),
        MeasurableSpace.comap (W h) inferInstance := by
  -- Product coordinates generate the raw band.
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, ← iSup_subtype'']
  simp_rw [MeasurableSpace.comap_comp]
  rfl

/-- The completed future band of [BI-7.4] is the raw future-vector
sigma-algebra joined with the ambient null sigma-algebra. -/
theorem noiseSigma_future_eq_comap_sup_nullSigmaAlgebra_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (t : ℝ) :
    GreensCDRP.noiseSigma P W (t : EReal) ⊤ (EReal.coe_lt_top t) =
      MeasurableSpace.comap (futureNoise W t) MeasurableSpace.pi ⊔
        GreensCDRP.nullSigmaAlgebra P := by
  -- Completion adjoins precisely the ambient null sigma-algebra.
  rw [comap_futureNoise_provider]
  rfl

/-- The original future vector is measurable in its completed band;
[BI-7.4]. No replacement of its coordinates is made. -/
theorem measurable_noiseSigma_futureNoise_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (t : ℝ) :
    Measurable[GreensCDRP.noiseSigma P W (t : EReal) ⊤ (EReal.coe_lt_top t)]
      (futureNoise W t) := by
  -- Each original coordinate is a generator of the completed band.
  rw [measurable_iff_comap_le, comap_futureNoise_provider]
  exact le_sup_left

private theorem past_measurable_profile
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ)) (hU : Measurable U)
    (hprof : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω)) :
    Measurable[initialPastSigma P S.W S.B s t hst] U := by
  -- Joint Green measurability and continuous spatial input permit integration.
  have hB : Measurable[initialPastSigma P S.W S.B s t hst] S.B :=
    (comap_measurable S.B).mono le_sup_left le_rfl
  have hnull : GreensCDRP.nullSigmaAlgebra P ≤ initialPastSigma P S.W S.B s t hst :=
    (GreensCDRP.nullSigmaAlgebra_le_noiseSigma P S.W _ _ _).trans le_sup_right
  let B := S.B
  have hzjoint := GreensCDRP.measurable_noiseSigma_rnField P S.W Z hZ s t hst
  rw [← BorelSpace.measurable_eq] at hzjoint
  have hint (x : ℝ) : Measurable[initialPastSigma P S.W S.B s t hst]
      (fun ω => ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
        initialProfile (S.B ω) lam y) := by
    let : MeasurableSpace Ω := initialPastSigma P S.W S.B s t hst
    have hz : Measurable (fun q : Ω × ℝ =>
        Z q.1 (⟨(s, q.2, t, x), hst.le⟩, 1)) := by
      exact hzjoint.comp ((measurable_fst.mono le_rfl le_sup_right).prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
    have hb : Measurable (fun q : Ω × ℝ => initialProfile (B q.1) lam q.2) := by
      change Measurable (fun q : Ω × ℝ => Real.exp (B q.1 q.2 + lam * q.2))
      exact ((continuous_eval.measurable.comp ((hB.comp measurable_fst).prodMk
        measurable_snd)).add (measurable_const.mul measurable_snd)).exp
    have hh : Measurable (fun q : Ω × ℝ => GreensCDRP.heat (t - s) (x - q.2)) := by
      unfold GreensCDRP.heat
      exact (measurable_const.mul
        ((measurable_const.sub measurable_snd).pow_const 2 |>.neg |>.div_const _).exp).mul
        measurable_const
    exact ((hh.mul hz).mul hb).stronglyMeasurable.integral_prod_right'.measurable
  -- Almost-sure spatial identities transfer each evaluation into the completed join.
  have heval (x : ℝ) : Measurable[initialPastSigma P S.W S.B s t hst]
      (fun ω => U ω x) := by
    apply GreensCDRP.measurable_of_ae_eq_of_nullSigmaAlgebra_le P hnull
      ((hint x).div (hint 0)) ((ContinuousMap.measurable_eval x).comp hU)
    exact hprof.mono (fun ω hω => hω.2 x)
  let : MeasurableSpace Ω := initialPastSigma P S.W S.B s t hst
  exact ContinuousMap.measurable_iff_eval.mpr heval

/-- At deterministic `s < t`, matching compact-open and slice-valued
versions of the normalized output are measurable in the completed initial/past
join; [BI-7.4]. One event supplies all integral guards and spatial identities.
Existence uses [BI-2.2] and the slice membership and embedding of [BI-7.3],
without requiring the invariance marginal. -/
theorem exists_brownian_normalized_superposition_past_measurable_versions_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ U : Ω → C(ℝ, ℝ), ∃ V : Ω → CicmSlice,
      Measurable[initialPastSigma P S.W S.B s t hst] U ∧
      Measurable[initialPastSigma P S.W S.B s t hst] V ∧
      (∀ ω : Ω, U ω = cicmSliceInclusion (V ω)) ∧
      ∀ᵐ ω ∂P,
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω) := by
  -- K17B supplies the common-event slice version and its Borel embedding.
  obtain ⟨_, V, _, hV, hprof⟩ := exists_brownian_cicmSlice_versions_provider P S Z hZ lam s t hst
  have he := measurableEmbedding_cicmSliceInclusion_provider
  have hU := he.measurable.comp hV
  have hp := hprof.mono (fun _ h => h.2)
  have hm := past_measurable_profile P S Z hZ lam s t hst _ hU hp
  exact ⟨cicmSliceInclusion ∘ V, V, hm, he.measurable_comp_iff.mp hm, fun _ => rfl, hp⟩

/-- The Brownian-input/past join is independent of the completed future
band; [BI-7.4]. Standing independence of `B` and the entire white noise and
orthogonality of the adjacent bands supply all independence premises. -/
theorem indep_initialPastSigma_noiseSigma_future_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (s t : ℝ) (hst : s < t) :
    Indep (initialPastSigma P S.W S.B s t hst)
      (GreensCDRP.noiseSigma P S.W (t : EReal) ⊤ (EReal.coe_lt_top t)) P := by
  have hBm : Measurable S.B := aemeasurable_iff_measurable.mp
    S.brownian.aemeasurable_and_zero_provider.1
  -- Both bands sit inside the sigma-algebra of the entire noise, completed by nulls.
  have hband (a b : EReal) (hab : a < b) :
      GreensCDRP.noiseSigma P S.W a b hab ≤
        MeasurableSpace.comap (fun ω h => S.W h ω) MeasurableSpace.pi ⊔
          GreensCDRP.nullSigmaAlgebra P := by
    unfold GreensCDRP.noiseSigma
    refine sup_le_sup (iSup₂_le fun f _ => ?_) le_rfl
    exact ((measurable_pi_apply f).comp
      (comap_measurable (fun ω h => S.W h ω))).comap_le
  have hinput := GreensCDRP.indep_sup_nullSigmaAlgebra_right P S.independent
  have hjoin := indep_of_indep_of_le_right hinput
    (sup_le (hband s t (EReal.coe_lt_coe_iff.2 hst))
      (hband t ⊤ (EReal.coe_lt_top t)))
  -- Orthogonality of adjacent bands and independence of the input give the join.
  exact GreensCDRP.indep_sup_of_indep_sup_of_indep P hBm.comap_le
    (GreensCDRP.noiseSigma_le P S.W S.white_noise.1 _ _ _)
    (GreensCDRP.noiseSigma_le P S.W S.white_noise.1 _ _ _) hjoin
    (GreensCDRP.indep_noiseSigma_noiseSigma_top P S.W S.white_noise s t
      (EReal.coe_lt_coe_iff.2 hst))

/-- Every measurable compact-open version of the normalized output is
past measurable and independent of the original future vector; [BI-7.4].
The version hypothesis identifies the actual guarded superposition on one
common spatial event; it assumes no measurability in a noise band. -/
theorem brownian_normalized_superposition_measurable_indep_futureNoise_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ))
    (hU : Measurable U)
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω)) :
    Measurable[initialPastSigma P S.W S.B s t hst] U ∧
      IndepFun U (futureNoise S.W t) P := by
  have hm := past_measurable_profile P S Z hZ lam s t hst U hU hU_profile
  refine ⟨hm, ?_⟩
  -- Measurable maps of independent sigma-algebras remain independent.
  exact indep_of_indep_of_le_left
    (indep_of_indep_of_le_right
      (indep_initialPastSigma_noiseSigma_future_provider P S s t hst)
      (measurable_noiseSigma_futureNoise_provider P S.W t).comap_le) hm.comap_le

/-- Every measurable version in the specified CICM slice is past measurable
and independent of the original future vector; [BI-7.4]. The slice has the
Borel structure induced by `cicmTopology`, as required by [BI-7.3]. -/
theorem brownian_normalized_superposition_cicmSlice_measurable_indep_futureNoise_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → CicmSlice)
    (hU : Measurable U)
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
        (cicmSliceInclusion (U ω))) :
    Measurable[initialPastSigma P S.W S.B s t hst] U ∧
      IndepFun U (futureNoise S.W t) P := by
  -- The Borel embedding transports past measurability to the slice.
  have he := measurableEmbedding_cicmSliceInclusion_provider
  have hm := he.measurable_comp_iff.mp (past_measurable_profile P S Z hZ lam s t hst
    (cicmSliceInclusion ∘ U) (he.measurable.comp hU) hU_profile)
  refine ⟨hm, ?_⟩
  exact indep_of_indep_of_le_left
    (indep_of_indep_of_le_right
      (indep_initialPastSigma_noiseSigma_future_provider P S s t hst)
      (measurable_noiseSigma_futureNoise_provider P S.W t).comap_le) hm.comap_le

end KPZInvariance
