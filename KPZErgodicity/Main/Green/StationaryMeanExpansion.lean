module

public import KPZErgodicity.Main.Green.StationaryMeanMoments
public import KPZErgodicity.Main.Busemann.BrownianRestartProofsAux
public import KPZInvariance.Setting

@[expose] public section

/-! # Physical mild equation for the stationary Brownian start

The `SHE`, `f-la`, and `NEind` identifications used before the short-time
expansion in lane B step 4. The filtration includes the independent Brownian
initial profile. All identities use the original noise/Brownian product.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZErgodicity

/-- The initial Brownian profile can be adjoined to the noise filtration
without changing future independence; `f-la`, `NEind`, and `SHE`. -/
theorem stationary_brownian_start_initial_filtration
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM] :
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration (P.prod BM) (fun h p => W h p.1) X₀ 0
    Measurable X₀ ∧ Measurable[G 0 le_rfl] X₀ ∧
      GreensCDRP.IsNoiseCompatible (P.prod BM) (fun h p => W h p.1) 0 G := by
  let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
  have hc : Continuous (fun B : C(ℝ, ℝ) => KPZInvariance.initialProfile B 0) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(ℝ, ℝ) × ℝ => Real.exp (p.1 p.2 + 0 * p.2))
    exact (continuous_eval.add (continuous_const.mul continuous_snd)).rexp
  have hm : Measurable X₀ := hc.measurable.comp measurable_snd
  have hw := GreensCDRP.isWhiteNoise_comp_measurePreserving
    (measurePreserving_fst (μ := P) (ν := BM)) hW
  refine ⟨hm, ?_, ?_⟩
  · -- The datum belongs to the initial sigma-algebra by construction.
    unfold KPZInvariance.initialFiltration
    rw [dite_eq_right (lt_irrefl (0 : ℝ))]
    exact (comap_measurable X₀).mono le_sup_left le_rfl
  · -- Product independence includes the full noise, hence its future band.
    have hi : IndepFun X₀ (fun p h => W h p.1) (P.prod BM) :=
      (indepFun_prod (X := fun ω h => W h ω)
        (Y := fun B => KPZInvariance.initialProfile B 0)
        (measurable_pi_iff.mpr hW.1) hc.measurable).symm
    apply GreensCDRP.isNoiseCompatible_comap_sup_noiseSigma (P.prod BM)
      (fun h p => W h p.1) hw X₀ hm 0
    apply indep_of_indep_of_le_right
      (GreensCDRP.indep_sup_nullSigmaAlgebra_right (P.prod BM) hi)
    unfold GreensCDRP.noiseSigma
    refine sup_le_sup ?_ le_rfl
    apply iSup₂_le
    intro f _
    exact ((measurable_pi_apply f).comp
      (comap_measurable (fun (p : BrownianStartSample Ω) h => W h p.1))).comap_le

/-- The physical Brownian-start Green integral has an adapted mild version
on the noise/Brownian product; `SHE`, `f-la`, and `NEind`. The version agrees
with the given positive continuous path on one event for every future point.
Both heat and physical Green integrability are retained explicitly. -/
theorem stationary_brownian_start_physical_mild
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)) :
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration (P.prod BM) (fun h p => W h p.1) X₀ 0
    (∀ᵐ p ∂P.prod BM, GreensCDRP.InitialHeatIntegrable 0 (X₀ p)) ∧
    (∀ᵐ p ∂P.prod BM, ∀ (t : ℝ) (ht : 0 < t) (x : ℝ),
      Integrable (fun y => GreensCDRP.greenFunction (Z p.1) 1 0 y t x ht * X₀ p y) ∧
      brownianStartValue 0 (U p) t ht.le x =
        ∫ y, GreensCDRP.greenFunction (Z p.1) 1 0 y t x ht * X₀ p y) ∧
    ∃ V : ℝ → ℝ → BrownianStartSample Ω → ℝ,
      GreensCDRP.IsSuperpositionProcess (fun p => Z p.1) 1 0 X₀ V ∧
      (∀ x p, V 0 x p = X₀ p x) ∧
      GreensCDRP.IsMildSolution (P.prod BM) (fun h p => W h p.1) 0 G 1
        (fun t x p => ∫ y, GreensCDRP.heat (t - 0) (x - y) * X₀ p y) V ∧
      (∀ᵐ p ∂P.prod BM, ∀ (t : ℝ) (ht : 0 ≤ t) (x : ℝ),
        V t x p = brownianStartValue 0 (U p) t ht x) := by
  let μ := P.prod BM
  let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
  let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
  have hw := GreensCDRP.isWhiteNoise_comp_measurePreserving
    (measurePreserving_fst (μ := P) (ν := BM)) hW
  have hz := GreensCDRP.isNormalizedGreenField_prod_fst BM hZ
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  have hi : IndepFun (fun p : BrownianStartSample Ω => p.2)
      (fun p h => W h p.1) μ :=
    (indepFun_prod (X := fun ω h => W h ω) (Y := id)
      (measurable_pi_iff.mpr hW.1) measurable_id).symm
  let S : KPZInvariance.Setting μ :=
    ⟨(fun h p => W h p.1), Prod.snd, hw,
      hb.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := BM)), hi⟩
  have hfilt := stationary_brownian_start_initial_filtration P W hW BM
  -- Brownian exponential moments and admissibility discharge the random-data hypotheses.
  have hpos : ∀ᵐ p ∂μ, ∀ y, 0 ≤ X₀ p y :=
    Filter.Eventually.of_forall (fun p y => (Real.exp_pos _).le)
  have hicm : ∀ᵐ p ∂μ, GreensCDRP.initialDensityMeasure (X₀ p) ∈ GreensCDRP.icm :=
    (KPZInvariance.initialProfile_ae_admissible_provider μ S 0).mono (fun _ h => h.2.2.2.1)
  have hBG := (KPZInvariance.initialProfile_hasExponentiallyBoundedInitialMoments_provider
    μ S 0).1
  obtain ⟨hheat, _, hall⟩ :=
    GreensCDRP.Provider.superposition_isMildSolution_and_ae_continuousOn_Ici_of_exponentially_bounded_initial_moments
      (BrownianStartSample Ω) μ (fun h p => W h p.1) hw (fun p => Z p.1) hz
      0 1 G hfilt.2.2 X₀ hfilt.2.1 hpos hicm hBG
  -- Use the prescribed superposition, including its Brownian initial endpoint.
  let V : ℝ → ℝ → BrownianStartSample Ω → ℝ := fun t x p =>
    if ht : 0 < t then (GreensCDRP.superposition (Z p.1) 1 0 t x ht
      (GreensCDRP.initialDensityMeasure (X₀ p))).toReal else X₀ p x
  have hV : GreensCDRP.IsSuperpositionProcess (fun p => Z p.1) 1 0 X₀ V := by
    intro t ht x p
    exact dite_eq_left ht
  have hV0 : ∀ x p, V 0 x p = X₀ p x := fun _ _ => dite_eq_right (lt_irrefl _)
  have hmild := (hall V hV hV0).1
  refine ⟨hheat, ?_, V, hV, hV0, hmild, ?_⟩
  · -- The approved physical relation already includes the Green integral test.
    filter_upwards [hU] with p hp
    intro t ht x
    have hv := brownianStartValue_solution (Z p.1) p.2 0 0 (U p) hp t ht x
    exact ⟨hv.2.2.2.1, hv.2.2.2.2.2.2⟩
  · -- The same finite superposition identifies every positive-time value.
    filter_upwards [hU] with p hp
    intro t ht x
    rcases eq_or_lt_of_le ht with heq | hlt
    · subst t
      rw [hV0]
      change (brownianTiltFamily p.2 0).1 x =
        (U p).1 (⟨0 - 0, sub_nonneg.mpr le_rfl⟩, x)
      simpa only [sub_self] using (hp.1 x).symm
    · rw [hV t hlt x p]
      exact (brownianStartValue_solution (Z p.1) p.2 0 0 (U p) hp t hlt x).2.2.2.2.2.1.symm

/-- Moving the time coordinate into the Walsh space-time pair preserves
the squared integral of a causal integrand; `SHE`, stochastic Fubini step.
The restricted and full product integrability conditions are explicit. -/
theorem StationaryMean.walsh_product_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (t : ℝ) (F : ℝ × (Ω × ℝ) → ℝ)
    (hzero : ∀ v, v.1 ∉ Ioo 0 t → F v = 0)
    (hi : Integrable (fun v => F v ^ 2)
      ((volume.restrict (Ioo 0 t)).prod (μ.prod volume))) :
    Integrable (fun p : Ω × (ℝ × ℝ) => F (p.2.1, (p.1, p.2.2)) ^ 2)
      (μ.prod volume) ∧
    (∫ p : Ω × (ℝ × ℝ), F (p.2.1, (p.1, p.2.2)) ^ 2 ∂μ.prod volume) =
      ∫ v, F v ^ 2 ∂(volume.restrict (Ioo 0 t)).prod (μ.prod volume) := by
  let E : Set (ℝ × (Ω × ℝ)) := Ioo 0 t ×ˢ univ
  have hE : MeasurableSet E := measurableSet_Ioo.prod MeasurableSet.univ
  have heq : E.indicator (fun v => F v ^ 2) = fun v => F v ^ 2 := by
    funext v
    by_cases hv : v.1 ∈ Ioo 0 t
    · exact indicator_of_mem (show v ∈ E from ⟨hv, mem_univ _⟩) _
    · rw [indicator_of_notMem (fun h => hv h.1), hzero v hv, zero_pow (by decide)]
  -- Extend the causal integrand by zero before permuting the full product.
  have hirest : IntegrableOn (fun v => F v ^ 2) E (volume.prod (μ.prod volume)) := by
    simpa only [IntegrableOn, E, ← Measure.restrict_prod_eq_prod_univ] using hi
  have hfull : Integrable (fun v => F v ^ 2) (volume.prod (μ.prod volume)) := by
    rw [← heq]
    exact (integrable_indicator_iff hE).mpr hirest
  let e : Ω × (ℝ × ℝ) ≃ᵐ ℝ × (Ω × ℝ) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
        MeasurableEquiv.prodAssoc)
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ) :
        (Ω × ℝ) × ℝ ≃ᵐ (ℝ × Ω) × ℝ)
      ((μ.prod volume).prod volume) ((volume.prod μ).prod volume) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := volume)).prod (MeasurePreserving.id volume)
  have hp : MeasurePreserving e (μ.prod volume) (volume.prod (μ.prod volume)) :=
    ((MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc μ volume volume)).trans hswap).trans
        (measurePreserving_prodAssoc volume μ volume)
  refine ⟨hp.integrable_comp_of_integrable hfull, ?_⟩
  calc
    (∫ p : Ω × (ℝ × ℝ), F (p.2.1, (p.1, p.2.2)) ^ 2 ∂μ.prod volume) =
        ∫ v, F v ^ 2 ∂volume.prod (μ.prod volume) := hp.integral_comp' (fun v => F v ^ 2)
    _ = ∫ v, F v ^ 2 ∂(volume.restrict (Ioo 0 t)).prod (μ.prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ, ← integral_indicator hE, heq]

/-- The physical Brownian-start stochastic convolution is a member of the
existing Walsh domain and satisfies the mild equation at temperature one;
`SHE`, `f-la`, and `NEind`. The terminal integrand uses the actual positive
solution only inside its causal domain. -/
theorem stationary_brownian_start_physical_walsh
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)) :
    let μ := P.prod BM
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
    GreensCDRP.IsNoiseCompatible μ (fun h p => W h p.1) 0 G ∧
    (∀ᵐ p ∂μ, GreensCDRP.InitialHeatIntegrable 0 (X₀ p)) ∧
    ∃ J : GreensCDRP.walshDomain μ 0 G →ₗᵢ[ℝ] Lp ℝ 2 μ,
      GreensCDRP.IsWalshIntegral μ (fun h p => W h p.1) 0 G J ∧
      ∀ (t : ℝ) (ht : 0 < t) (x : ℝ),
        let F := fun p : BrownianStartSample Ω × (ℝ × ℝ) =>
          if hs : p.2.1 ∈ Ioo 0 t then
            GreensCDRP.heat (t - p.2.1) (x - p.2.2) *
              brownianStartValue 0 (U p.1) p.2.1 hs.1.le p.2.2 else 0
        MemLp F 2 (μ.prod volume) ∧
        Integrable (fun p => F p ^ 2) (μ.prod volume) ∧
        ∃ X : GreensCDRP.walshDomain μ 0 G,
          ((X : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
            =ᵐ[μ.prod volume] F ∧
          (fun p => brownianStartValue 0 (U p) t ht.le x) =ᵐ[μ]
            fun p => (∫ y, GreensCDRP.heat (t - 0) (x - y) * X₀ p y) + (J X) p := by
  let μ := P.prod BM
  let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
  let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
  obtain ⟨hheat, _, V, _, _, hmild, hVU⟩ :=
    stationary_brownian_start_physical_mild P W hW Z hZ BM hBM U hU
  obtain ⟨J, hJ, hconv⟩ := hmild.2.2
  refine ⟨(stationary_brownian_start_initial_filtration P W hW BM).2.2,
    hheat, J, hJ, ?_⟩
  intro t ht x
  dsimp only
  let F := fun p : BrownianStartSample Ω × (ℝ × ℝ) =>
    if hs : p.2.1 ∈ Ioo 0 t then GreensCDRP.heat (t - p.2.1) (x - p.2.2) *
      brownianStartValue 0 (U p.1) p.2.1 hs.1.le p.2.2 else 0
  obtain ⟨X, hX, hEq⟩ := hconv t ht x
  -- The common path identity transfers to sample × space-time.
  have hrep : ((X : Lp ℝ 2 (μ.prod volume)) :
      BrownianStartSample Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume] F := by
    have hprod := (Measure.quasiMeasurePreserving_fst
      (μ := μ) (ν := (volume : Measure (ℝ × ℝ)))).ae hVU
    filter_upwards [hX, hprod] with p hp hpath
    rw [hp]
    by_cases hs : p.2.1 ∈ Ioo 0 t
    · rw [indicator_of_mem hs, one_mul, hpath p.2.1 hs.1.le p.2.2]
      simp only [F, dite_eq_left hs]
    · rw [indicator_of_notMem hs, zero_mul, zero_mul]
      simp only [F, dite_eq_right hs]
  -- Membership comes from the Green/mild construction, not the envelope alone.
  have hFX := Lp.memLp X.val
  have hF : MemLp F 2 (μ.prod volume) := hFX.ae_eq hrep
  refine ⟨hF, hF.integrable_sq, X, hrep, ?_⟩
  filter_upwards [hEq, hVU] with p hp hpath
  rw [← hpath t ht.le x, hp, one_mul]

/-- The checked terminal envelope in Walsh's sample × (time × space)
convention, with the exact restricted-time product identity; `SHE`, the
repaired stochastic Fubini estimate. The constant depends only on the window. -/
theorem stationary_brownian_start_walsh_product_bound (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω) (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
        (_hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
        (U : BrownianStartSample Ω → BrownianStartSolution) (_hUm : Measurable U)
        (_hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
        (t : ℝ) (_ht : 0 < t) (_htT : t ≤ T) (x : ℝ),
        let F := fun v : ℝ × (BrownianStartSample Ω × ℝ) =>
          if hs : v.1 ∈ Ioo 0 t then GreensCDRP.heat (t - v.1) (x - v.2.2) *
            brownianStartValue 0 (U v.2.1) v.1 hs.1.le v.2.2 else 0
        let H := fun p : BrownianStartSample Ω × (ℝ × ℝ) => F (p.2.1, (p.1, p.2.2))
        Integrable (fun v => F v ^ 2)
          ((volume.restrict (Ioo 0 t)).prod ((P.prod BM).prod volume)) ∧
        Integrable (fun p => H p ^ 2) ((P.prod BM).prod volume) ∧
        MemLp H 2 ((P.prod BM).prod volume) ∧
        (∫ p, H p ^ 2 ∂(P.prod BM).prod volume) =
          (∫ v, F v ^ 2 ∂(volume.restrict (Ioo 0 t)).prod ((P.prod BM).prod volume)) ∧
        (∫ p, H p ^ 2 ∂(P.prod BM).prod volume) ≤
          C * Real.exp (2 * |x|) * Real.sqrt t := by
  obtain ⟨C, hC, hbound⟩ := stationary_brownian_start_walsh_terminal_bound T
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ BM _ hBM U hUm hU t ht htT x
  dsimp only
  let F := fun v : ℝ × (BrownianStartSample Ω × ℝ) =>
    if hs : v.1 ∈ Ioo 0 t then GreensCDRP.heat (t - v.1) (x - v.2.2) *
      brownianStartValue 0 (U v.2.1) v.1 hs.1.le v.2.2 else 0
  -- Reuse the established square-integrable terminal envelope.
  obtain ⟨hi, hb⟩ := hbound Ω P W hW Z hZ BM hBM U hUm hU t ht htT x
  have hzero : ∀ v, v.1 ∉ Ioo 0 t → F v = 0 := by
    intro v hv
    exact dite_eq_right hv
  obtain ⟨hprod, heq⟩ := StationaryMean.walsh_product_integral (P.prod BM) t F hzero hi
  -- Walsh-domain membership is supplied separately by the mild construction.
  obtain ⟨_, _, J, _, hconv⟩ :=
    stationary_brownian_start_physical_walsh P W hW Z hZ BM hBM U hU
  refine ⟨hi, hprod, (hconv t ht x).1, heq, ?_⟩
  exact heq.trans_le hb

end KPZErgodicity

end
