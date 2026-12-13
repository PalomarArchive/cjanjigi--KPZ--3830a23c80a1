module

public import KPZErgodicity.Main.Green.StationaryBusemannRationalLaw
public import KPZErgodicity.Main.Green.BrownianStateInvariance
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter

/-- Restrict the joint law of `stationary_busemann_signed_spatial_law` to the
spatial line through zero, retaining the entire continuous path. -/
theorem stationary_busemann_anchored_spatial_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (t lam : ℝ) :
    @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ, ℝ)
      (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
      (fun ω => (signedSpatialIncrements (B ω) lam .minus t).comp
        ⟨fun x => (0, x), by fun_prop⟩)
      (fun b => (brownianSpatialIncrements b lam).comp
        ⟨fun x => (0, x), by fun_prop⟩)
      (HermiteSobolev.completedMeasure P.1) Q := by
  -- Precomposition preserves the joint path law on the spatial line.
  have hm : Measurable (fun f : C(ℝ × ℝ, ℝ) =>
      f.comp ⟨fun x : ℝ => (0, x), by fun_prop⟩) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact ContinuousMap.measurable_eval (0, x)
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  exact (stationary_busemann_signed_spatial_law ι U R P W hW hrecall Z hZ B hB Q
    ((PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider Q _).mp hQ)
    t lam .minus).comp hm

 /-- The anchored exponential profile is normalized and has every Gaussian-weight
integral, using `stationary_busemann_anchored_spatial_law` and
`brownian_profile_domain_ae`. -/
theorem stationary_busemann_anchored_profile_ae
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (t lam : ℝ) :
    ∀ᵐ ω ∂(HermiteSobolev.completedMeasure P.1),
      (fun x => Real.exp (B ω lam .minus ((t, 0), (t, x)))) ∈ GreensCDRP.cicm ∧
      Real.exp (B ω lam .minus ((t, 0), (t, 0))) = 1 := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  -- Transfer the measurable path-domain and zero-coordinate event.
  have hlaw := stationary_busemann_anchored_spatial_law ι U R P W hW hrecall Z hZ B hB Q hQ t lam
  have hm : MeasurableSet {f : C(ℝ, ℝ) | f ∈ brownianProfileDomain 0 ∧ f 0 = 0} :=
    (measurableSet_brownian_profile_domain 0).inter
      ((measurableSet_singleton 0).preimage (ContinuousMap.measurable_eval 0))
  have hb : ∀ᵐ b ∂Q, (brownianSpatialIncrements b lam).comp
      ⟨fun x => (0, x), by fun_prop⟩ ∈
        {f : C(ℝ, ℝ) | f ∈ brownianProfileDomain 0 ∧ f 0 = 0} := by
    filter_upwards [brownian_profile_domain_ae Q hQ lam, hQ.1.eval_zero_ae_eq_zero] with b hb hz
    change b 0 = 0 at hz
    constructor
    · change (fun x => KPZInvariance.initialProfile _ 0 x) ∈ GreensCDRP.cicm
      change (fun x => KPZInvariance.initialProfile b lam x) ∈ GreensCDRP.cicm at hb
      convert hb using 1
      funext x
      simp [KPZInvariance.initialProfile, brownianSpatialIncrements, hz]
    · simp [brownianSpatialIncrements]
  have ha := hlaw.symm.ae_mem_snd hm hb
  filter_upwards [ha] with ω hω
  constructor
  · simpa [brownianProfileDomain, KPZInvariance.initialProfile, signedSpatialIncrements] using hω.1
  · simpa [signedSpatialIncrements] using congrArg Real.exp hω.2


private def statePath (s : AppendixCExtension.State) : C(ℝ, ℝ) :=
  ⟨s.1.1, s.1.2.1⟩

private theorem statePath_embedding : MeasurableEmbedding statePath := by
  let : PolishSpace AppendixCExtension.State := AppendixCExtension.normalized_profile_polish.1
  -- The continuous profile inclusion is an injective map from a Polish space.
  have hc : Continuous statePath := by
    have hp : Continuous (fun f : AppendixCExtension.Profile =>
        (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
      continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val
    exact hp.comp continuous_subtype_val
  have hi : Function.Injective statePath := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) h
  exact hc.measurableEmbedding hi

private theorem statePath_map_comap {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (hs : MeasurableSet s) (hae : ∀ᵐ a ∂μ, a ∈ s)
    (F : α → C(ℝ, ℝ)) (hF : Measurable F)
    (G : s → AppendixCExtension.State) (hG : Measurable G)
    (hFG : ∀ a : s, statePath (G a) = F a.1) :
    Measure.map statePath (Measure.map G (Measure.comap (Subtype.val : s → α) μ)) =
      Measure.map F μ := by
  -- The inclusion of the full-measure subtype returns the original measure.
  rw [Measure.map_map statePath_embedding.measurable hG]
  have heq : statePath ∘ G = F ∘ (Subtype.val : s → α) := funext hFG
  rw [heq, ← Measure.map_map hF measurable_subtype_coe,
    map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem hae]

/-- At each fixed time, `stationary_busemann_signed_spatial_law` identifies
 the normalized Busemann profile's State law with `brownianStateLaw`. -/
theorem stationary_busemann_state_marginal
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (t lam : ℝ) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    Measure.map (fun ω : {ω : HermiteSobolev.HDual //
        (fun x => Real.exp (B ω lam .minus ((t, 0), (t, x)))) ∈ GreensCDRP.cicm ∧
        Real.exp (B ω lam .minus ((t, 0), (t, 0))) = 1} =>
      (⟨⟨fun x => Real.exp (B ω.1 lam .minus ((t, 0), (t, x))), ω.2.1⟩,
        ω.2.2⟩ : AppendixCExtension.State))
      (Measure.comap Subtype.val (HermiteSobolev.completedMeasure P.1)) =
      brownianStateLaw Q lam := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ := HermiteSobolev.completedMeasure P.1
  let X : HermiteSobolev.HDual → C(ℝ, ℝ) := fun ω =>
    ⟨fun x => Real.exp (B ω lam .minus ((t, 0), (t, x))), by fun_prop⟩
  let Y : C(ℝ, ℝ) → C(ℝ, ℝ) := fun b =>
    ⟨fun x => Real.exp (b x - b 0 + lam * x), by fun_prop⟩
  let D : Set HermiteSobolev.HDual := {ω |
    (fun x => Real.exp (B ω lam .minus ((t, 0), (t, x)))) ∈ GreensCDRP.cicm ∧
      Real.exp (B ω lam .minus ((t, 0), (t, 0))) = 1}
  let S : D → AppendixCExtension.State := fun ω =>
    ⟨⟨fun x => Real.exp (B ω.1 lam .minus ((t, 0), (t, x))), ω.2.1⟩, ω.2.2⟩
  -- Rational evaluations give measurability of the two continuous readouts.
  have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b lam .minus) :=
    Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le .minus le_rfl))
  have hX : Measurable X := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact (((ContinuousMap.measurable_eval ((t, 0), (t, x))).comp hev).comp hB.1).exp
  have hY : Measurable Y := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact (((ContinuousMap.measurable_eval x).sub (ContinuousMap.measurable_eval 0)).add_const _).exp
  have hS : Measurable S := by
    apply (AppendixCExtension.measurable_state_iff S).mpr
    intro q
    exact (ContinuousMap.measurable_eval (q : ℝ)).comp (hX.comp measurable_subtype_coe)
  -- Rational Gaussian tests and evaluation at zero describe the actual domain.
  have hD : MeasurableSet D := by
    let L : HermiteSobolev.HDual → C(ℝ, ℝ) := fun ω =>
      ⟨fun x => B ω lam .minus ((t, 0), (t, x)), by fun_prop⟩
    have hL : Measurable L := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro x
      exact ((ContinuousMap.measurable_eval ((t, 0), (t, x))).comp hev).comp hB.1
    have heq : D = L ⁻¹' (brownianProfileDomain 0 ∩ {f | f 0 = 0}) := by
      ext ω
      simp [D, L, brownianProfileDomain, KPZInvariance.initialProfile]
    rw [heq]
    exact ((measurableSet_brownian_profile_domain 0).inter
      ((measurableSet_singleton 0).preimage (ContinuousMap.measurable_eval 0))).preimage hL
  have haD : ∀ᵐ ω ∂μ, ω ∈ D :=
    stationary_busemann_anchored_profile_ae ι U R P W hW hrecall Z hZ B hB Q hQ t lam
  -- Exponentiating the joint anchored path law retains the entire profile.
  have hexp : Measurable (fun f : C(ℝ, ℝ) =>
      (⟨fun x => Real.exp (f x), by fun_prop⟩ : C(ℝ, ℝ))) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact (ContinuousMap.measurable_eval x).exp
  have hlaw : @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ, ℝ)
      (HermiteSobolev.completedSigma P.1) inferInstance inferInstance X Y μ Q := by
    have h := (stationary_busemann_anchored_spatial_law ι U R P W hW hrecall
      Z hZ B hB Q hQ t lam).comp hexp
    convert h using 1 <;> funext z <;> apply ContinuousMap.ext <;> intro x <;>
      simp [X, Y, signedSpatialIncrements, brownianSpatialIncrements]
  -- Map both subtype-comap measures into the common continuous-profile space.
  apply statePath_embedding.map_injective
  change Measure.map statePath (Measure.map S (Measure.comap (Subtype.val : D → _) μ)) = _
  rw [statePath_map_comap μ D hD haD X hX S hS (fun _ => rfl)]
  unfold brownianStateLaw
  rw [statePath_map_comap Q (brownianProfileDomain lam)
    (measurableSet_brownian_profile_domain lam) (brownian_profile_domain_ae Q hQ lam)
    Y hY _ (measurable_brownian_normalized_profile lam)]
  · exact hlaw.map_eq
  · intro b
    apply ContinuousMap.ext
    intro x
    exact brownian_initial_state_pointwise lam b x

/-- Mapping `stationary_busemann_state_marginal` to profile classes gives the
literal Brownian class law at the same fixed time. -/
theorem stationary_busemann_class_marginal
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (t lam : ℝ) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    Measure.map continuousStateClass
      (Measure.map (fun ω : {ω : HermiteSobolev.HDual //
        (fun x => Real.exp (B ω lam .minus ((t, 0), (t, x)))) ∈ GreensCDRP.cicm ∧
        Real.exp (B ω lam .minus ((t, 0), (t, 0))) = 1} =>
        (⟨⟨fun x => Real.exp (B ω.1 lam .minus ((t, 0), (t, x))), ω.2.1⟩,
          ω.2.2⟩ : AppendixCExtension.State))
        (Measure.comap Subtype.val (HermiteSobolev.completedMeasure P.1))) =
      brownianClassLaw Q lam := by
  -- Push the already identified State law through the class map.
  exact congrArg (Measure.map continuousStateClass)
    (stationary_busemann_state_marginal ι U R P W hW hrecall Z hZ B hB Q hQ t lam)
end KPZErgodicity

end
