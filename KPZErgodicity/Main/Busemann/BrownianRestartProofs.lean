module

public import KPZErgodicity.Main.Busemann.BrownianRestart
public import KPZErgodicity.Main.Busemann.BrownianRestartProofsAux
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity

universe u


/-- The normalized restart step in `lm:stat`: the cut profile exists uniquely,
and every later normalized profile is its normalized slice superposition.
The initial cut `S = T` is included using the initial-density identity. -/
theorem finite_start_normalized_restart_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam S T : ℝ) (hst : S ≤ T) :
    ∀ᵐ p ∂P.prod BM, ∀ u : BrownianStartSolution,
      is_brownian_start_solution (Z p.1) p.2 lam S u →
      ∃! v : KPZInvariance.CicmSlice,
        is_finite_start_normalized_slice S T hst u v ∧
        ∀ (r : ℝ) (htr : T < r),
          KPZInvariance.IsNormalizedSliceSuperpositionProfile (Z p.1) v T r htr
            (fun x => brownianStartValue S u r (hst.trans htr.le) x /
              brownianStartValue S u r (hst.trans htr.le) 0) := by
  filter_upwards [brownian_start_cut_mem_cicm P W hW Z hZ BM hBM lam S T hst,
    brownian_start_restart_integral P W hW Z hZ BM hBM lam S T hst] with p hcut hrestart
  intro u hu
  let f : ℝ → ℝ := fun x => brownianStartValue S u T hst x
  have hf : f ∈ GreensCDRP.cicm := hcut u hu
  have hfpos (x : ℝ) : 0 < f x := u.2 _
  -- Divide the admissible cut profile by its positive value at zero.
  have hnorm : (fun x => f x / f 0) ∈ GreensCDRP.cicm := by
    refine ⟨hf.1.div_const _, fun x => div_pos (hfpos x) (hfpos 0), ?_⟩
    intro a ha
    have hi := (GreensCDRP.integrable_cicm ⟨f, hf⟩ ha).div_const (f 0)
    have he : (fun x => Real.exp (-(a * x ^ 2)) * (f x / f 0)) =
        (fun x => (Real.exp (-(a * x ^ 2)) * f x) / f 0) := by
      funext x
      ring
    exact (he.symm ▸ hi).lintegral_lt_top
  let v : KPZInvariance.CicmSlice :=
    ⟨⟨fun x => f x / f 0, hnorm⟩, div_self (hfpos 0).ne'⟩
  refine ⟨v, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro r htr
    have hscaled (x : ℝ) :
        (fun y => GreensCDRP.greenFunction (Z p.1) 1 T y r x htr * v.1.1 y) =
        (fun y => (GreensCDRP.greenFunction (Z p.1) 1 T y r x htr * f y) / f 0) := by
      funext y
      exact (mul_div_assoc (GreensCDRP.greenFunction (Z p.1) 1 T y r x htr) (f y) (f 0)).symm
    have hmass (x : ℝ) :
        (∫ y, GreensCDRP.greenFunction (Z p.1) 1 T y r x htr * v.1.1 y) =
        brownianStartValue S u r (hst.trans htr.le) x / f 0 := by
      rw [hscaled, integral_div, (hrestart u hu r htr x).2]
    refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
    · rw [hscaled]
      exact (hrestart u hu r htr x).1.div_const _
    · rw [hmass]
      exact div_pos (u.2 _) (hfpos 0)
    · intro x
      rw [hmass x, hmass 0, div_div_div_cancel_right₀ (hfpos 0).ne']
  · intro w hw
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact hw.1 x



/-- Before `lm:tight`: for any countable dense slope set, the physical formula
gives almost everywhere measurable readouts at every start and a measurable
family of their guarded probability laws on each fixed future window.
These conclusions hold for any versions of the physical solution. -/
theorem finite_start_law_measurable_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) (hD : D.Countable) (hdense : Dense D)
    (T : ℝ) (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) :
    ∃ hreadout : ∀ S : Set.Iic T,
        AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM),
      Measurable (fun S => finiteStartLaw P BM D T U S (hreadout S)) ∧
      ∀ S : Set.Iic T,
        IsProbabilityMeasure (finiteStartLaw P BM D T U S (hreadout S)) := by
  have _ := hdense
  classical
  let : Countable D := hD.to_subtype
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
  obtain ⟨V, hVm, hV⟩ :=
    exists_measurable_brownian_start_family_provider P W hW Z hZ BM hBM
  let R := fun q : Set.Iic T × BrownianStartSample Ω =>
    finiteStartLawReadout D T V q.1 q.2
  -- Countable path evaluations give a jointly measurable canonical readout.
  have hR : Measurable R := by
    dsimp only [R, finiteStartLawReadout]
    apply Measurable.prodMk (measurable_fst.comp measurable_snd)
    apply measurable_pi_iff.mpr
    intro lam
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    have heval (t : Set.Ici T) (x : ℝ) : Measurable (fun q : Set.Iic T × BrownianStartSample Ω =>
        brownianStartValue q.1 (V (q.1, lam) q.2) t (q.1.2.trans t.2) x) := by
      let param : Set.Iic T × BrownianStartSample Ω → (ℝ × ℝ) × BrownianStartSample Ω :=
        fun q => (((q.1 : ℝ), (lam : ℝ)), q.2)
      have hparam : Measurable param :=
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
      have hpath : Measurable (fun q : Set.Iic T × BrownianStartSample Ω =>
          (V (q.1, lam) q.2).1) :=
        measurable_subtype_coe.comp (hVm.comp hparam)
      have hpoint : Measurable (fun q : Set.Iic T × BrownianStartSample Ω =>
          ((⟨(t : ℝ) - q.1, sub_nonneg.mpr (q.1.2.trans t.2)⟩ : Set.Ici (0 : ℝ)), x)) := by
        fun_prop
      exact continuous_eval.measurable.comp (hpath.prodMk hpoint)
    exact (heval v.2.1 v.2.2).log.sub (heval v.1.1 v.1.2).log
  -- Uniqueness identifies arbitrary physical versions at each fixed start.
  have heq (S : Set.Iic T) : finiteStartLawReadout D T U S =ᵐ[P.prod BM]
      finiteStartLawReadout D T V S := by
    have hsol := brownian_start_solution_existsUnique_provider P W hW Z hZ BM hBM
    have huall : ∀ᵐ p ∂P.prod BM, ∀ lam : D,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p) :=
      ae_all_iff.mpr (fun lam => hU S lam)
    have hvall : ∀ᵐ p ∂P.prod BM, ∀ lam : D,
        is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p) :=
      ae_all_iff.mpr (fun lam => hV S lam)
    filter_upwards [hsol, huall, hvall] with p hp hu hv
    dsimp only [finiteStartLawReadout]
    congr 1
    funext lam
    rw [(hp S lam).unique (hu lam) (hv lam)]
  have hreadout (S : Set.Iic T) :
      AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM) :=
    (hR.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr (heq S).symm
  have hlaw (S : Set.Iic T) : finiteStartLaw P BM D T U S (hreadout S) =
      (P.prod BM).map (fun p => R (S, p)) := by
    rw [finiteStartLaw, Measure.mapₗ_mk_apply_of_aemeasurable]
    exact Measure.map_congr (heq S)
  refine ⟨hreadout, ?_, ?_⟩
  · -- Parameterized pushforwards preserve measurability, including the base coordinate.
    have hm := (Measure.measurable_map R hR).comp
      (Measurable.map_prodMk_left (ν := P.prod BM) (α := Set.Iic T))
    have hmapeq (S : Set.Iic T) :
        ((P.prod BM).map (Prod.mk S)).map R = (P.prod BM).map (fun p => R (S, p)) :=
      Measure.map_map hR (measurable_const.prodMk measurable_id)
    change Measurable (fun S => ((P.prod BM).map (Prod.mk S)).map R) at hm
    simpa only [hmapeq, ← hlaw] using hm
  · intro S
    rw [hlaw]
    infer_instance


/-- `lm:stat`, `PS=PT`: for each deterministic slope and ordered pair of
starts, future Green and future increments have the same joint law as a fresh
start at the cut. The physical versions are specified by `NEind`; no past
Green coordinate is included in this distributional identity. -/
theorem finite_start_joint_future_law_of_deps
    (h_isNormalizedGreenField_completed_prod_fst : BrownianRestartGreenTransport.{u, 0})
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam S T : ℝ) (hst : S ≤ T)
    (US UT : BrownianStartSample Ω → BrownianStartSolution)
    (hUS : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam S (US p))
    (hUT : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam T (UT p)) :
    IdentDistrib
      (fun p => (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hst (US p)))
      (fun p => (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (UT p)))
      (P.prod BM) (P.prod BM) := by
  classical
  have hgreen : Measurable (fun p : BrownianStartSample Ω => brownianFutureGreen (Z p.1) T) :=
    ((measurable_futureGreen_noiseSigma P W Z hZ T).mono
      (GreensCDRP.noiseSigma_le P W hW.1 _ _ _) le_rfl).comp measurable_fst
  have hmS := hgreen.aemeasurable.prodMk
    (aemeasurable_finiteStartIncrements P W hW Z hZ BM hBM lam S T hst US hUS)
  have hmT := hgreen.aemeasurable.prodMk
    (aemeasurable_finiteStartIncrements P W hW Z hZ BM hBM lam T T le_rfl UT hUT)
  rcases eq_or_lt_of_le hst with heq | hlt
  · subst T
    apply IdentDistrib.of_ae_eq hmS
    filter_upwards [brownian_start_solution_existsUnique_provider P W hW Z hZ BM hBM,
      hUS, hUT] with p hp hs ht
    rw [(hp S lam).unique hs ht]
  · refine ⟨hmS, hmT, ?_⟩
    -- Prepare the physical identities on the Borel product before completing it.
    have hrs := (brownian_start_restart_integral P W hW Z hZ BM hBM lam S T hst).and hUS
    have hrt := (brownian_start_restart_integral P W hW Z hZ BM hBM lam T T le_rfl).and hUT
    have hsetup := completed_brownian_setting_of_transport h_isNormalizedGreenField_completed_prod_fst P W hW Z hZ BM hBM
    let μ₀ := P.prod BM
    let mc := @NullMeasurableSpace.instMeasurableSpace (BrownianStartSample Ω) inferInstance μ₀
    let μc := μ₀.completion
    have hmcS := aemeasurable_on_completion μ₀ hmS
    have hmcT := aemeasurable_on_completion μ₀ hmT
    have hprobc : IsProbabilityMeasure μc := ⟨measure_univ (μ := μ₀)⟩
    let : MeasurableSpace (BrownianStartSample Ω) := mc
    let : IsProbabilityMeasure μc := hprobc
    let : μc.IsComplete := Measure.completion.isComplete μ₀
    obtain ⟨A, hAw, hAb, hAZ⟩ := hsetup
    let ZZ : GreensCDRP.NormalizedGreenField (BrownianStartSample Ω) := fun p => Z p.1
    obtain ⟨F, V, hFm, hVm, hprof⟩ :=
      KPZInvariance.exists_brownian_cicmSlice_versions_provider μc A ZZ hAZ lam S T hlt
    have hFprof := hprof.mono (fun _ hp => hp.1)
    have hVprof := hprof.mono (fun _ hp => hp.2)
    -- BI supplies the normalized cut marginal and independence from future noise.
    have hVL := KPZInvariance.brownian_normalized_superposition_cicmSlice_identDistrib_provider
      μc A ZZ hAZ lam S T hlt F V hFm hVm hFprof hVprof
    have hVI := (KPZInvariance.brownian_normalized_superposition_cicmSlice_measurable_indep_futureNoise_provider
      μc A ZZ hAZ lam S T hlt V hVm hVprof).2
    obtain ⟨r, hr, hrid, _⟩ := KPZInvariance.exists_measurable_cicmSlice_retraction
    have hFI₀ := A.independent.comp
      (hr.comp (KPZInvariance.continuous_initialProfile lam).measurable)
      (show Measurable (fun η : (Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → ℝ) =>
        fun h : ↥(GreensCDRP.timeBandL2 (T : EReal) ⊤ (EReal.coe_lt_top T)) => η h.1) from
        measurable_pi_iff.mpr (fun h => measurable_pi_apply h.1))
    have hFeq : (fun p => r (KPZInvariance.initialProfile (A.B p) lam)) =ᵐ[μc] F := by
      filter_upwards [hFprof] with p hp
      rw [← hp, hrid]
    have hFI : IndepFun F (KPZInvariance.futureNoise A.W T) μc :=
      hFI₀.congr hFeq (Filter.EventuallyEq.refl _ _)
    have hpair := joint_futureGreen_identDistrib_of_futureNoise μc A.W A.white_noise
      ZZ hAZ T V F hVL hVI hFI
    have hcutS : ∀ᵐ p ∂μc, is_finite_start_normalized_slice S T hst (US p) (V p) := by
      filter_upwards [hVprof, hUS] with p hv hu
      have hb : A.B p = p.2 := congrFun hAb p
      have hv₀ : KPZInvariance.IsNormalizedBrownianSuperpositionProfile
          (ZZ p) (A.B p) lam S T hlt (KPZInvariance.cicmSliceInclusion (V p)) := hv
      rw [hb] at hv₀
      intro x
      have hx := brownianStartValue_solution (Z p.1) p.2 lam S (US p) hu T hlt x
      have h0 := brownianStartValue_solution (Z p.1) p.2 lam S (US p) hu T hlt 0
      change KPZInvariance.cicmSliceInclusion (V p) x =
        brownianStartValue S (US p) T hst x / brownianStartValue S (US p) T hst 0
      rw [hv₀.2 x, hx.2.2.2.2.2.2, h0.2.2.2.2.2.2]
      rfl
    have hcutT : ∀ᵐ p ∂μc, is_finite_start_normalized_slice T T le_rfl (UT p) (F p) := by
      filter_upwards [hFprof, hUT] with p hf hu
      have hb : A.B p = p.2 := congrFun hAb p
      have hf₀ : KPZInvariance.cicmSliceInclusion (F p) =
          KPZInvariance.initialProfile (A.B p) lam := hf
      rw [hb] at hf₀
      have he (x : ℝ) : brownianStartValue T (UT p) T le_rfl x = (F p).1.1 x := by
        change brownianStartValue T (UT p) T le_rfl x = KPZInvariance.cicmSliceInclusion (F p) x
        simpa only [brownianStartValue, sub_self] using
          (hu.1 x).trans (congrArg (fun f : C(ℝ, ℝ) => f x) hf₀).symm
      intro x
      rw [he x, he 0, (F p).2, div_one]
    have hreS : ∀ᵐ p ∂μc, ∀ (r : ℝ) (htr : T < r) (x : ℝ),
        Integrable (fun y => GreensCDRP.greenFunction (ZZ p) 1 T y r x htr *
          brownianStartValue S (US p) T hst y) ∧
        (∫ y, GreensCDRP.greenFunction (ZZ p) 1 T y r x htr *
          brownianStartValue S (US p) T hst y) =
          brownianStartValue S (US p) r (hst.trans htr.le) x :=
      hrs.mono (fun _ hp => hp.1 _ hp.2)
    have hreT : ∀ᵐ p ∂μc, ∀ (r : ℝ) (htr : T < r) (x : ℝ),
        Integrable (fun y => GreensCDRP.greenFunction (ZZ p) 1 T y r x htr *
          brownianStartValue T (UT p) T le_rfl y) ∧
        (∫ y, GreensCDRP.greenFunction (ZZ p) 1 T y r x htr *
          brownianStartValue T (UT p) T le_rfl y) =
          brownianStartValue T (UT p) r htr.le x :=
      hrt.mono (fun _ hp => hp.1 _ hp.2)
    -- Map the paired law through the same physical restart ratio readout.
    have hfinal := restart_joint_law_of_cut_profiles μc ZZ S T hst US UT V F
      hmcS hmcT hcutS hcutT hreS hreT hpair
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply_of_aemeasurable hmS hs, Measure.map_apply_of_aemeasurable hmT hs]
    exact hfinal.measure_mem_eq hs



/-- `lm:stat`, `blam-dist`: the entire same-time spatial increment field at
each deterministic cut has its Brownian drift law. -/
theorem finite_start_spatial_brownian_law_of_deps
    (h_isNormalizedGreenField_completed_prod_fst : BrownianRestartGreenTransport.{u, 0})
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam S T : ℝ) (hst : S ≤ T)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam S (U p)) :
    IdentDistrib (fun p => finiteStartSpatialIncrements S T hst (U p))
      (fun p : BrownianStartSample Ω => brownianSpatialIncrements p.2 lam)
      (P.prod BM) (P.prod BM) := by
  classical
  obtain ⟨V, _, hV⟩ := exists_measurable_brownian_start_family_provider P W hW Z hZ BM hBM
  let UT : BrownianStartSample Ω → BrownianStartSolution := fun p => V (T, lam) p
  have hUT : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam T (UT p) := hV T lam
  have hjoint := finite_start_joint_future_law_of_deps h_isNormalizedGreenField_completed_prod_fst P W hW Z hZ BM hBM
    lam S T hst U UT hU hUT
  -- Restrict the joint continuous-path law to the spatial field at the cut.
  let E : C(BrownianFutureGreenDomain T, ℝ) × FiniteStartIncrementPath T → C(ℝ × ℝ, ℝ) :=
    fun a => ⟨fun q => a.2 ((⟨T, le_rfl⟩, q.1), (⟨T, le_rfl⟩, q.2)),
      a.2.continuous.comp (by fun_prop)⟩
  have hE : Measurable E := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    change Measurable (fun a : C(BrownianFutureGreenDomain T, ℝ) × FiniteStartIncrementPath T =>
      a.2 ((⟨T, le_rfl⟩, q.1), (⟨T, le_rfl⟩, q.2)))
    exact (ContinuousMap.measurable_eval _).comp measurable_snd
  have hspatial : IdentDistrib (fun p => finiteStartSpatialIncrements S T hst (U p))
      (fun p => finiteStartSpatialIncrements T T le_rfl (UT p)) (P.prod BM) (P.prod BM) :=
    hjoint.comp hE
  apply hspatial.trans
  apply IdentDistrib.of_ae_eq hspatial.aemeasurable_snd
  filter_upwards [hUT] with p hp
  apply ContinuousMap.ext
  intro q
  have hv (x : ℝ) : brownianStartValue T (UT p) T le_rfl x = Real.exp (p.2 x + lam * x) := by
    simpa only [brownianStartValue, sub_self] using
      (show (UT p).1 (⟨0, le_rfl⟩, x) = Real.exp (p.2 x + lam * x) from hp.1 x)
  change Real.log (brownianStartValue T (UT p) T le_rfl q.2) -
    Real.log (brownianStartValue T (UT p) T le_rfl q.1) =
    p.2 q.2 - p.2 q.1 + lam * (q.2 - q.1)
  rw [hv q.2, hv q.1, Real.log_exp, Real.log_exp]
  ring



/-- `lm:stat`, `PS=PT`: future Green and future increments at a deterministic
cut have the same joint law as a fresh Brownian start at that cut. -/
theorem finite_start_joint_future_law_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam S T : ℝ) (hst : S ≤ T)
    (US UT : BrownianStartSample Ω → BrownianStartSolution)
    (hUS : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam S (US p))
    (hUT : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam T (UT p)) :
    IdentDistrib
      (fun p => (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hst (US p)))
      (fun p => (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (UT p)))
      (P.prod BM) (P.prod BM) := by
  exact finite_start_joint_future_law_of_deps brownianRestartGreenTransport
    P W hW Z hZ BM hBM lam S T hst US UT hUS hUT

/-- `lm:stat`, `blam-dist`: the spatial increment field at a deterministic
cut has the Brownian increment law with the prescribed drift. -/
theorem finite_start_spatial_brownian_law_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam S T : ℝ) (hst : S ≤ T)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam S (U p)) :
    IdentDistrib (fun p => finiteStartSpatialIncrements S T hst (U p))
      (fun p : BrownianStartSample Ω => brownianSpatialIncrements p.2 lam)
      (P.prod BM) (P.prod BM) := by
  exact finite_start_spatial_brownian_law_of_deps brownianRestartGreenTransport
    P W hW Z hZ BM hBM lam S T hst U hU

end KPZErgodicity

end
