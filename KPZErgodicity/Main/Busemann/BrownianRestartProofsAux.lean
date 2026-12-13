module

public import KPZErgodicity.Main.Busemann.BrownianRestart
public import KPZErgodicity.Main.Busemann.BrownianStartProofs
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import KPZInvariance.StateSpace.Slice
public import KPZInvariance.Noise.FutureIndependence
public import PathLaws.Brownian.MeasureTransport
public import KPZInvariance.Provider.MainTheorem.BrownianNormalizedSuperpositionCicmSliceIdentDistrib

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity

universe u v

/-- The general transport input for `lm:stat`: completing an independent
product preserves the pulled-back white noise and normalized chaos field.
This proposition is an explicit pending input, not an asserted theorem. -/
def BrownianRestartGreenTransport : Prop :=
  ∀ {Ω : Type u} {Ξ : Type v} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (W : GreensCDRP.SpaceTimeNoise Ω), GreensCDRP.IsWhiteNoise P W →
    ∀ (Z : GreensCDRP.NormalizedGreenField Ω),
    GreensCDRP.IsNormalizedGreenField P W Z →
    letI : MeasurableSpace (Ω × Ξ) :=
      @NullMeasurableSpace.instMeasurableSpace (Ω × Ξ) inferInstance (P.prod Q)
    GreensCDRP.IsWhiteNoise (P.prod Q).completion (fun h p => W h p.1) ∧
      GreensCDRP.IsNormalizedGreenField (P.prod Q).completion
        (fun h p => W h p.1) (fun p => Z p.1)

/-- The transport step in `lm:stat`: completing an independent product
preserves both the white noise and its normalized Green field. -/
theorem brownianRestartGreenTransport : BrownianRestartGreenTransport.{u, v} := by
  intro Ω Ξ _ _ P _ Q _ W hW Z hZ
  -- Pull white noise back to the product and then complete its measure.
  have hwhite := GreensCDRP.isWhiteNoise_completion
    (GreensCDRP.isWhiteNoise_comp_measurePreserving
      (measurePreserving_fst (μ := P) (ν := Q)) hW)
  -- The merged transport theorem preserves the Green field on that completion.
  have hgreen := GreensCDRP.isNormalizedGreenField_completed_prod_fst Q hZ
  exact ⟨hwhite, hgreen⟩

/-- `lm:stat`: the general transport input supplies the complete-space BI
setting, with the original independent Brownian and noise coordinates. -/
theorem completed_brownian_setting_of_transport
    (htransport : BrownianRestartGreenTransport.{u, 0})
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    letI : MeasurableSpace (Ω × C(ℝ, ℝ)) :=
      @NullMeasurableSpace.instMeasurableSpace (Ω × C(ℝ, ℝ)) inferInstance (P.prod BM)
    ∃ S : KPZInvariance.Setting (P.prod BM).completion,
      S.W = (fun h p => W h p.1) ∧ S.B = Prod.snd ∧
      GreensCDRP.IsNormalizedGreenField (P.prod BM).completion S.W (fun p => Z p.1) := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  have hbp := hb.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := BM))
  have hi : IndepFun (fun p : Ω × C(ℝ, ℝ) => p.2)
      (fun p h => W h p.1) (P.prod BM) :=
    (indepFun_prod (X := fun ω h => W h ω) (Y := id)
      (measurable_pi_iff.mpr hW.1) measurable_id).symm
  have hic := (PathLaws.indepFun_completion_iff (P.prod BM)
    (fun p : Ω × C(ℝ, ℝ) => p.2) (fun p h => W h p.1)).mpr hi
  have hbc := hbp.completion
  obtain ⟨hwc, hzc⟩ := htransport P BM W hW Z hZ
  exact ⟨⟨(fun h p => W h p.1), Prod.snd, hwc, hbc, hic⟩, rfl, rfl, hzc⟩

/-- `lm:stat`: the positive cut profile is Gaussian admissible, including at
its initial time. -/
theorem brownian_start_cut_mem_cicm
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam S T : ℝ) (hst : S ≤ T) :
    ∀ᵐ p ∂P.prod BM, ∀ u : BrownianStartSolution,
      is_brownian_start_solution (Z p.1) p.2 lam S u →
      (fun x => brownianStartValue S u T hst x) ∈ GreensCDRP.cicm := by
  filter_upwards [Measure.QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM))
      (GreensCDRP.Provider.superposition_withDensity_mem_icm Ω P W hW Z hZ),
    Measure.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := BM))
      (brownian_tilt_initial_data_provider BM hBM)] with p hp hB
  intro u hu
  have hc : Continuous (fun x => brownianStartValue S u T hst x) :=
    u.1.continuous.comp (by fun_prop)
  refine ⟨hc, fun x => u.2 _, ?_⟩
  intro a ha
  rcases eq_or_lt_of_le hst with heq | hlt
  · subst T
    have hv (x : ℝ) : brownianStartValue S u S hst x = (brownianTiltFamily p.2 lam).1 x := by
      simpa only [brownianStartValue, sub_self] using hu.1 x
    simp_rw [hv]
    exact ((hB lam).1.2.2 a ha).lintegral_lt_top
  · -- Preservation identifies the density measure at the positive cut.
    have hpres := (hp _ _ (hB lam).2 (hB lam).2 S T 1 hlt).1
    have hdensity (x : ℝ) :
        GreensCDRP.superposition (Z p.1) 1 S T x hlt (brownianInitialMeasure p.2 lam) =
          ENNReal.ofReal (brownianStartValue S u T hst x) := by
      have hv := brownianStartValue_solution (Z p.1) p.2 lam S u hu T hlt x
      rw [hv.2.2.2.2.2.1, ENNReal.ofReal_toReal hv.2.2.1.ne]
      rfl
    have hfun : (fun x => GreensCDRP.superposition (Z p.1) 1 S T x hlt
        (brownianInitialMeasure p.2 lam)) =
        (fun x => ENNReal.ofReal (brownianStartValue S u T hst x)) := funext hdensity
    rw [hfun] at hpres
    have hw := hpres.2 a ha
    rw [lintegral_withDensity_eq_lintegral_mul _ hc.measurable.ennreal_ofReal
      (by fun_prop)] at hw
    convert hw using 1
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * brownianStartValue S u T hst x) =
      ENNReal.ofReal (brownianStartValue S u T hst x) * ENNReal.ofReal (Real.exp (-(a * x ^ 2)))
    rw [← ENNReal.ofReal_mul (show 0 ≤ brownianStartValue S u T hst x from (u.2 _).le), mul_comm]

/-- `lm:stat`: recovery identifies the unnormalized restart integral before
cancelling the random value at the cut. -/
theorem brownian_start_restart_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam S T : ℝ) (hst : S ≤ T) :
    ∀ᵐ p ∂P.prod BM, ∀ u : BrownianStartSolution,
      is_brownian_start_solution (Z p.1) p.2 lam S u →
      ∀ (r : ℝ) (htr : T < r) (x : ℝ),
        Integrable (fun y => GreensCDRP.greenFunction (Z p.1) 1 T y r x htr *
          brownianStartValue S u T hst y) ∧
        (∫ y, GreensCDRP.greenFunction (Z p.1) 1 T y r x htr *
          brownianStartValue S u T hst y) =
          brownianStartValue S u r (hst.trans htr.le) x := by
  filter_upwards [finite_start_recovery_provider P W hW Z hZ BM hBM S lam] with p hp
  intro u hu r htr x
  rcases eq_or_lt_of_le hst with heq | hlt
  · subst T
    have hv (y : ℝ) : brownianStartValue S u S hst y = (brownianTiltFamily p.2 lam).1 y := by
      simpa only [brownianStartValue, sub_self] using hu.1 y
    simp_rw [hv]
    have hval := brownianStartValue_solution (Z p.1) p.2 lam S u hu r htr x
    exact ⟨hval.2.2.2.1, hval.2.2.2.2.2.2.symm⟩
  · -- Exponentiating the guarded recovery identity recovers the positive value.
    obtain ⟨hi, hpos, he, _, _, _⟩ := hp u hu T T r 0 x hlt htr hlt
    refine ⟨hi, ?_⟩
    have h0 : 0 < brownianStartValue S u T hst 0 := u.2 _
    have hr : 0 < brownianStartValue S u r (hst.trans htr.le) x := u.2 _
    have hexp := congrArg Real.exp he
    change Real.exp (Real.log (brownianStartValue S u r (hst.trans htr.le) x) -
      Real.log (brownianStartValue S u T hst 0)) =
      Real.exp (Real.log ((∫ y, GreensCDRP.greenFunction (Z p.1) 1 T y r x htr *
        brownianStartValue S u T hst y) / brownianStartValue S u T hst 0)) at hexp
    rw [Real.exp_sub, Real.exp_log hr, Real.exp_log h0,
      Real.exp_log (div_pos hpos h0)] at hexp
    exact (div_left_inj' h0.ne').mp hexp.symm

/-- `PS=PT`: the continuous future Green readout is measurable for its
completed future-noise band, by endpoint evaluations. -/
theorem measurable_futureGreen_noiseSigma
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (T : ℝ) :
    Measurable[GreensCDRP.noiseSigma P W (T : EReal) ⊤ (EReal.coe_lt_top T)]
      (fun ω => brownianFutureGreen (Z ω) T) := by
  let : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
    (show IsOpen GreensCDRP.strictTimeOrderedQuadruples from
      isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (BrownianFutureGreenDomain T) :=
    (show IsClosed {p : ↥GreensCDRP.strictTimeOrderedQuadruples | T ≤ p.1.1} from
      isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  have hpt (p : BrownianFutureGreenDomain T) :
      Measurable[GreensCDRP.noiseSigma P W (T : EReal) ⊤ (EReal.coe_lt_top T)]
        (fun ω => brownianFutureGreen (Z ω) T p) := by
    have he := GreensCDRP.measurable_noiseSigma_rnField_apply P W Z hZ
      p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 1 p.1.2
    have hm := he.mono
      (GreensCDRP.noiseSigma_mono P W _ (EReal.coe_lt_top T) (EReal.coe_le_coe_iff.mpr p.2) le_top) le_rfl
    exact hm.const_mul _
  let : MeasurableSpace Ω :=
    GreensCDRP.noiseSigma P W (T : EReal) ⊤ (EReal.coe_lt_top T)
  exact ContinuousMap.measurable_iff_eval.mpr hpt

/-- `PS=PT`: independence from the future-noise vector passes to the
continuous future Green field, including ambient null events. -/
theorem indepFun_futureGreen_of_futureNoise
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (T : ℝ)
    (F : Ω → α) (hind : IndepFun F (KPZInvariance.futureNoise W T) P) :
    IndepFun F (fun ω => brownianFutureGreen (Z ω) T) P := by
  have hm := measurable_futureGreen_noiseSigma P W Z hZ T
  rw [KPZInvariance.noiseSigma_future_eq_comap_sup_nullSigmaAlgebra_provider] at hm
  exact indep_of_indep_of_le_right
    (GreensCDRP.indep_sup_nullSigmaAlgebra_right P hind) hm.comap_le

/-- `PS=PT`: equal profile marginals independent of the future noise give
equal joint laws with the entire continuous future Green coordinate. -/
theorem joint_futureGreen_identDistrib_of_futureNoise
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (T : ℝ)
    (F H : Ω → α) (hlaw : IdentDistrib F H P P)
    (hF : IndepFun F (KPZInvariance.futureNoise W T) P)
    (hH : IndepFun H (KPZInvariance.futureNoise W T) P) :
    IdentDistrib (fun ω => (F ω, brownianFutureGreen (Z ω) T))
      (fun ω => (H ω, brownianFutureGreen (Z ω) T)) P P := by
  have hgreen : Measurable (fun ω => brownianFutureGreen (Z ω) T) :=
    (measurable_futureGreen_noiseSigma P W Z hZ T).mono
      (GreensCDRP.noiseSigma_le P W hW.1 _ _ _) le_rfl
  -- Map the two independent pairs and substitute the common profile marginal.
  refine ⟨hlaw.aemeasurable_fst.prodMk hgreen.aemeasurable,
    hlaw.aemeasurable_snd.prodMk hgreen.aemeasurable, ?_⟩
  rw [(indepFun_futureGreen_of_futureNoise P W Z hZ T F hF).map_prod_eq_prod_map_map
    hlaw.aemeasurable_fst hgreen.aemeasurable,
    (indepFun_futureGreen_of_futureNoise P W Z hZ T H hH).map_prod_eq_prod_map_map
    hlaw.aemeasurable_snd hgreen.aemeasurable, hlaw.map_eq]

/-- `PS=PT`: a measurable representative remains valid on completion. -/
theorem aemeasurable_on_completion
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) {f : Ω → E} (hf : AEMeasurable f μ) :
    letI : MeasurableSpace Ω :=
      @NullMeasurableSpace.instMeasurableSpace Ω inferInstance μ
    AEMeasurable f μ.completion := by
  refine ⟨hf.mk f, ?_, hf.ae_eq_mk⟩
  exact fun _ hs => (hf.measurable_mk hs).nullMeasurableSet

/-- `PS=PT`: arbitrary physical versions have measurable increment paths,
by uniqueness and the jointly measurable physical family. -/
theorem aemeasurable_finiteStartIncrements
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam S T : ℝ) (hst : S ≤ T)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam S (U p)) :
    AEMeasurable (fun p => finiteStartIncrements S T hst (U p)) (P.prod BM) := by
  let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
  obtain ⟨V, hVm, hV⟩ := exists_measurable_brownian_start_family_provider P W hW Z hZ BM hBM
  have hfixed : Measurable (fun p => V (S, lam) p) :=
    hVm.comp (measurable_const.prodMk measurable_id)
  have hinc : Measurable (fun p => finiteStartIncrements S T hst (V (S, lam) p)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    exact (((ContinuousMap.measurable_eval _).comp
      (measurable_subtype_coe.comp hfixed)).log).sub
      (((ContinuousMap.measurable_eval _).comp
        (measurable_subtype_coe.comp hfixed)).log)
  apply hinc.aemeasurable.congr
  filter_upwards [brownian_start_solution_existsUnique_provider P W hW Z hZ BM hBM,
    hV S lam, hU] with p hp hv hu
  rw [(hp S lam).unique hv hu]

/-- `PS=PT`: a continuous-path coordinate is determined in law by all of
its evaluations, while retaining an arbitrary measurable first coordinate. -/
theorem identDistrib_prod_continuous_of_eval
    {Ω A I : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace I] [LocallyCompactSpace I] [SecondCountableTopology I]
    (μ : Measure Ω) (f g : Ω → A × C(I, ℝ))
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hlaw : IdentDistrib (fun ω => ((f ω).1, fun i => (f ω).2 i))
      (fun ω => ((g ω).1, fun i => (g ω).2 i)) μ μ) : IdentDistrib f g μ μ := by
  let e : A × C(I, ℝ) → A × (I → ℝ) := fun p => (p.1, fun i => p.2 i)
  have he : Measurable e := measurable_fst.prodMk
    (measurable_pi_iff.mpr (fun i => (ContinuousMap.measurable_eval i).comp measurable_snd))
  have hσ : MeasurableSpace.comap e inferInstance = (inferInstance : MeasurableSpace (A × C(I, ℝ))) := by
    apply le_antisymm he.comap_le
    let : MeasurableSpace (A × C(I, ℝ)) := MeasurableSpace.comap e inferInstance
    have hfst : Measurable (fun p : A × C(I, ℝ) => p.1) :=
      (measurable_fst : Measurable (Prod.fst : A × (I → ℝ) → A)).comp (comap_measurable e)
    have hsnd : Measurable (fun p : A × C(I, ℝ) => p.2) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro i
      exact (measurable_pi_apply i).comp (measurable_snd.comp (comap_measurable e))
    have hh := (hfst.prodMk hsnd).comap_le
    rw [show (fun p : A × C(I, ℝ) => (p.1, p.2)) = id from rfl,
      MeasurableSpace.comap_id] at hh
    exact hh
  refine ⟨hf, hg, Measure.ext (fun s hs => ?_)⟩
  have hsc : MeasurableSet[MeasurableSpace.comap e inferInstance] s := hσ.symm ▸ hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hsc
  rw [Measure.map_apply_of_aemeasurable hf (he ht),
    Measure.map_apply_of_aemeasurable hg (he ht)]
  exact hlaw.measure_mem_eq ht

/-- `PS=PT`: the restart integral maps a joint cut-profile and future-Green
law to the joint physical increment law; positive scalar factors cancel. -/
theorem restart_joint_law_of_cut_profiles
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → GreensCDRP.NormalizedGreenFunction)
    (S T : ℝ) (hst : S ≤ T)
    (US UT : Ω → BrownianStartSolution) (VS VT : Ω → KPZInvariance.CicmSlice)
    (hmS : AEMeasurable (fun p => (brownianFutureGreen (z p) T,
      finiteStartIncrements S T hst (US p))) μ)
    (hmT : AEMeasurable (fun p => (brownianFutureGreen (z p) T,
      finiteStartIncrements T T le_rfl (UT p))) μ)
    (hcutS : ∀ᵐ p ∂μ, is_finite_start_normalized_slice S T hst (US p) (VS p))
    (hcutT : ∀ᵐ p ∂μ, is_finite_start_normalized_slice T T le_rfl (UT p) (VT p))
    (hrestartS : ∀ᵐ p ∂μ, ∀ (r : ℝ) (htr : T < r) (x : ℝ),
      Integrable (fun y => GreensCDRP.greenFunction (z p) 1 T y r x htr *
        brownianStartValue S (US p) T hst y) ∧
      (∫ y, GreensCDRP.greenFunction (z p) 1 T y r x htr *
        brownianStartValue S (US p) T hst y) =
        brownianStartValue S (US p) r (hst.trans htr.le) x)
    (hrestartT : ∀ᵐ p ∂μ, ∀ (r : ℝ) (htr : T < r) (x : ℝ),
      Integrable (fun y => GreensCDRP.greenFunction (z p) 1 T y r x htr *
        brownianStartValue T (UT p) T le_rfl y) ∧
      (∫ y, GreensCDRP.greenFunction (z p) 1 T y r x htr *
        brownianStartValue T (UT p) T le_rfl y) =
        brownianStartValue T (UT p) r htr.le x)
    (hlaw : IdentDistrib (fun p => (VS p, brownianFutureGreen (z p) T))
      (fun p => (VT p, brownianFutureGreen (z p) T)) μ μ) :
    IdentDistrib (fun p => (brownianFutureGreen (z p) T, finiteStartIncrements S T hst (US p)))
      (fun p => (brownianFutureGreen (z p) T, finiteStartIncrements T T le_rfl (UT p))) μ μ := by
  let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
  let : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
    (show IsOpen GreensCDRP.strictTimeOrderedQuadruples from
      isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (BrownianFutureGreenDomain T) :=
    (show IsClosed {p : ↥GreensCDRP.strictTimeOrderedQuadruples | T ≤ p.1.1} from
      isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  -- Evaluation formulas suffice; no solution is selected for arbitrary inputs.
  let R := fun a : KPZInvariance.CicmSlice × C(BrownianFutureGreenDomain T, ℝ) =>
    (a.2, fun q : BrownianFuturePoint T × BrownianFuturePoint T =>
      Real.log (if h : T < (q.2.1 : ℝ) then
        ∫ y : ℝ, a.2 ⟨⟨(T, y, q.2.1, q.2.2), h⟩, le_rfl⟩ * a.1.1.1 y
        else a.1.1.1 q.2.2) -
      Real.log (if h : T < (q.1.1 : ℝ) then
        ∫ y : ℝ, a.2 ⟨⟨(T, y, q.1.1, q.1.2), h⟩, le_rfl⟩ * a.1.1.1 y
        else a.1.1.1 q.1.2))
  have hR : Measurable R := by
    dsimp only [R]
    apply Measurable.prodMk measurable_snd
    apply measurable_pi_iff.mpr
    intro q
    have heval (t : Set.Ici T) (x : ℝ) : Measurable
        (fun a : KPZInvariance.CicmSlice × C(BrownianFutureGreenDomain T, ℝ) =>
          if h : T < (t : ℝ) then
            ∫ y : ℝ, a.2 ⟨⟨(T, y, t, x), h⟩, le_rfl⟩ * a.1.1.1 y
          else a.1.1.1 x) := by
      by_cases h : T < (t : ℝ)
      · simp only [dite_eq_left h]
        have hk : Measurable (fun w :
            (KPZInvariance.CicmSlice × C(BrownianFutureGreenDomain T, ℝ)) × ℝ =>
            w.1.2 ⟨⟨(T, w.2, t, x), h⟩, le_rfl⟩ * w.1.1.1.1 w.2) := by
          have hg := continuous_eval.measurable.comp
            ((measurable_snd.comp measurable_fst).prodMk
              (show Measurable (fun w :
                (KPZInvariance.CicmSlice × C(BrownianFutureGreenDomain T, ℝ)) × ℝ =>
                (⟨⟨(T, w.2, t, x), h⟩, le_rfl⟩ : BrownianFutureGreenDomain T)) by fun_prop))
          have hv : Measurable (fun w :
              (KPZInvariance.CicmSlice × C(BrownianFutureGreenDomain T, ℝ)) × ℝ =>
              w.1.1.1.1 w.2) := continuous_eval.measurable.comp
            ((KPZInvariance.measurableEmbedding_cicmSliceInclusion_provider.measurable.comp
              (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
          exact hg.mul hv
        exact hk.stronglyMeasurable.integral_prod_right'.measurable
      · simp only [dite_eq_right h]
        exact (ContinuousMap.measurable_eval x).comp
          (KPZInvariance.measurableEmbedding_cicmSliceInclusion_provider.measurable.comp measurable_fst)
    exact (heval q.2.1 q.2.2).log.sub (heval q.1.1 q.1.2).log
  have hformula (p : Ω) (A : ℝ) (hAT : A ≤ T) (u : BrownianStartSolution)
      (v : KPZInvariance.CicmSlice)
      (hc : is_finite_start_normalized_slice A T hAT u v)
      (hr : ∀ (r : ℝ) (htr : T < r) (x : ℝ),
        Integrable (fun y => GreensCDRP.greenFunction (z p) 1 T y r x htr *
          brownianStartValue A u T hAT y) ∧
        (∫ y, GreensCDRP.greenFunction (z p) 1 T y r x htr *
          brownianStartValue A u T hAT y) = brownianStartValue A u r (hAT.trans htr.le) x) :
      R (v, brownianFutureGreen (z p) T) =
        (brownianFutureGreen (z p) T, fun q => finiteStartIncrements A T hAT u q) := by
    have hp0 : 0 < brownianStartValue A u T hAT 0 := u.2 _
    have hvalue (t : Set.Ici T) (x : ℝ) :
        (if h : T < (t : ℝ) then
          ∫ y : ℝ, brownianFutureGreen (z p) T ⟨⟨(T, y, t, x), h⟩, le_rfl⟩ * v.1.1 y
          else v.1.1 x) = brownianStartValue A u t (hAT.trans t.2) x /
            brownianStartValue A u T hAT 0 := by
      by_cases h : T < (t : ℝ)
      · rw [dite_eq_left h]
        have he : (fun y => brownianFutureGreen (z p) T ⟨⟨(T, y, t, x), h⟩, le_rfl⟩ * v.1.1 y) =
            (fun y => (GreensCDRP.greenFunction (z p) 1 T y t x h *
              brownianStartValue A u T hAT y) / brownianStartValue A u T hAT 0) := by
          funext y
          rw [hc y]
          exact (mul_div_assoc _ _ _).symm
        rw [he, integral_div, (hr t h x).2]
      · rw [dite_eq_right h, hc x]
        have ht : (t : ℝ) = T := le_antisymm (le_of_not_gt h) t.2
        simp only [brownianStartValue, ht]
    dsimp only [R]
    congr 1
    funext q
    rw [hvalue q.2.1 q.2.2, hvalue q.1.1 q.1.2,
      Real.log_div (show 0 < brownianStartValue A u q.2.1 (hAT.trans q.2.1.2) q.2.2 from u.2 _).ne' hp0.ne',
      Real.log_div (show 0 < brownianStartValue A u q.1.1 (hAT.trans q.1.1.2) q.1.2 from u.2 _).ne' hp0.ne']
    change
      (Real.log (brownianStartValue A u q.2.1 (hAT.trans q.2.1.2) q.2.2) -
        Real.log (brownianStartValue A u T hAT 0)) -
      (Real.log (brownianStartValue A u q.1.1 (hAT.trans q.1.1.2) q.1.2) -
        Real.log (brownianStartValue A u T hAT 0)) =
      Real.log (brownianStartValue A u q.2.1 (hAT.trans q.2.1.2) q.2.2) -
        Real.log (brownianStartValue A u q.1.1 (hAT.trans q.1.1.2) q.1.2)
    ring
  have hs := hlaw.comp hR
  have heS : (R ∘ fun p => (VS p, brownianFutureGreen (z p) T)) =ᵐ[μ]
      (fun p => (brownianFutureGreen (z p) T, fun q => finiteStartIncrements S T hst (US p) q)) := by
    filter_upwards [hcutS, hrestartS] with p hc hr
    exact hformula p S hst (US p) (VS p) hc hr
  have heT : (R ∘ fun p => (VT p, brownianFutureGreen (z p) T)) =ᵐ[μ]
      (fun p => (brownianFutureGreen (z p) T, fun q => finiteStartIncrements T T le_rfl (UT p) q)) := by
    filter_upwards [hcutT, hrestartT] with p hc hr
    exact hformula p T le_rfl (UT p) (VT p) hc hr
  exact identDistrib_prod_continuous_of_eval μ _ _ hmS hmT
    (((IdentDistrib.of_ae_eq hs.aemeasurable_fst heS).symm.trans hs).trans
      (IdentDistrib.of_ae_eq hs.aemeasurable_snd heT))

end KPZErgodicity

end
