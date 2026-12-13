module

public import KPZHorizon.HighTemperatureLimitAux2
public import KPZHorizon.Frozen.DifferenceLaw.IsDifferenceTailIntegral
public import KPZHorizon.Frozen.DifferenceLaw.IsDifferenceHalfIntegral
public import KPZHorizon.Frozen.DifferenceLaw.DifferenceDrift
public import KPZHorizon.Frozen.DifferenceLaw.DifferenceLogRatio
public import KPZHorizon.Frozen.DifferenceLaw.DifferenceGammaProfile
public import KPZHorizon.Frozen.DifferenceLaw.HorizonHalfDifference
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Continuous-path integral realizations for H `thm:lambda-F` and `inc_dist`. -/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues Set
open scoped NNReal

universe u

namespace KPZHorizon.DifferenceLaw

private theorem continuous_weight (β : PositiveTemperature) (lam : ℝ) (B : C(ℝ, ℝ)) :
    Continuous (differenceWeight β lam B) := by
  unfold differenceWeight
  fun_prop

private theorem tail_integrable (β : PositiveTemperature) (lam : ℝ) (B : C(ℝ, ℝ))
    (h : IntegrableOn (differenceWeight β lam B) (Iic 0)) (y : ℝ) :
    IntegrableOn (differenceWeight β lam B) (Iic y) := by
  -- H `inc_dist`: only a compact interval is added to the left tail.
  have hc := (continuous_weight β lam B).integrableOn_Icc
    (μ := volume) (a := 0) (b := max 0 y)
  exact (h.union hc).mono_set (by
    intro x hx
    by_cases hx0 : x ≤ 0
    · exact Or.inl hx0
    · exact Or.inr ⟨(not_le.mp hx0).le, hx.trans (le_max_right 0 y)⟩)

private theorem measurable_tail_realization (β : PositiveTemperature) (lam : ℝ) :
    ∃ T : C(ℝ, ℝ) → PositiveTailIntegralPath, Measurable T ∧
      ∀ B, IntegrableOn (differenceWeight β lam B) (Iic 0) →
        is_difference_tail_integral β lam B (T B) := by
  -- Construct the cumulative integral on its actual integrability domain.
  let S := {B : C(ℝ, ℝ) | IntegrableOn (differenceWeight β lam B) (Iic 0)}
  have hw : Continuous (fun z : C(ℝ, ℝ) × ℝ => differenceWeight β lam z.1 z.2) := by
    unfold differenceWeight
    fun_prop
  have mS : MeasurableSet S :=
    measurableSet_integrable (μ := volume.restrict (Iic 0)) hw.measurable.stronglyMeasurable
  let T : S → PositiveTailIntegralPath := fun B =>
    ⟨⟨fun y => ∫ x in Iic y, differenceWeight β lam B.1 x,
      continuous_integral_Iic (continuous_weight β lam B.1)
        (tail_integrable β lam B.1 B.2)⟩, fun y => by
      have : NeZero (volume (Iic y)) := ⟨by simp⟩
      exact integral_exp_pos (tail_integrable β lam B.1 B.2 y)⟩
  have mT : Measurable T := by
    apply Measurable.subtype_mk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    have hj : Continuous (fun z : S × ℝ => differenceWeight β lam z.1.1 z.2) :=
      hw.comp (continuous_subtype_val.prodMap continuous_id)
    exact (hj.measurable.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Iic y))).measurable
  -- Extend a path-valued random element off the domain, which is null under
  -- each Brownian law used below. All asserted formulas retain their guards.
  obtain ⟨T', mT', hT'⟩ := (MeasurableEmbedding.subtype_coe mS).exists_measurable_extend mT
    (fun _ => ⟨⟨ContinuousMap.const ℝ 1, fun _ => zero_lt_one⟩⟩)
  refine ⟨T', mT', fun B hB y => ?_⟩
  have he : T' B = T ⟨B, hB⟩ := congrFun hT' ⟨B, hB⟩
  exact ⟨tail_integrable β lam B hB y, by rw [he]; rfl⟩

private theorem measurable_log_ratio (β : PositiveTemperature) :
    Measurable (differenceLogRatio β) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  exact measurable_const.mul
    (((ContinuousMap.measurable_eval y).comp measurable_subtype_coe).div
      ((ContinuousMap.measurable_eval 0).comp measurable_subtype_coe)).log

private theorem queue_difference (β : PositiveTemperature) (p : QueueInput β)
    (A : PositiveTailIntegralPath)
    (hA : ∀ y, A.1 y = queueWeightIntegral β p y) (y : ℝ) :
    d β p y - p.1.1 y = differenceLogRatio β A y := by
  -- H `inc_dist`: reuse the pointwise queue formula and its integral guards.
  have hs := intervalIntegral.integral_Iic_sub_Iic (p.2.2 0).2.1 (p.2.2 y).2.1
  change queueWeightIntegral β p y - queueWeightIntegral β p 0 =
    ∫ x in 0..y, queueWeight β p.1.1 p.1.2 x at hs
  rw [← hA y, ← hA 0] at hs
  rw [(HighTemperature.d_difference_log β p y).2]
  change β.1⁻¹ * Real.log (1 + (queueWeightIntegral β p 0)⁻¹ *
    ∫ x in 0..y, queueWeight β p.1.1 p.1.2 x) = β.1⁻¹ * Real.log (A.1 y / A.1 0)
  rw [← hA 0, ← hs]
  congr 2
  field_simp [(A.2 0).ne']
  ring

/-- H `thm:lambda-F`, full-line clause: the two input Brownian paths reduce
to one Brownian difference and the guarded ratio of cumulative integrals. -/
theorem full_line_law (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P)
    (lam : OrderedDrifts 2) {Ω : Type u} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B Q) :
    ∃ A : Ω → PositiveTailIntegralPath,
      AEMeasurable A Q ∧
      (∀ᵐ ω ∂Q, is_difference_tail_integral β (differenceDrift lam) (B ω) (A ω)) ∧
      IdentDistrib (horizonDifference lam) (fun ω => differenceLogRatio β (A ω)) P Q := by
  classical
  have hlam : 0 < differenceDrift lam := sub_pos.mpr (lam.2 (by decide : (0 : Fin 2) < 1))
  obtain ⟨T, mT, hT⟩ := measurable_tail_realization β (differenceDrift lam)
  obtain ⟨X, hX, _⟩ := reciprocal_exponential_functional_gamma_provider
    Q B hB β (differenceDrift lam) hlam
  have hA : ∀ᵐ ω ∂Q, is_difference_tail_integral β (differenceDrift lam) (B ω) (T (B ω)) := by
    filter_upwards [hX] with ω hω
    exact hT (B ω) hω.2.1
  refine ⟨fun ω => T (B ω), mT.comp_aemeasurable hB.aemeasurable_and_zero_provider.1, hA, ?_⟩
  -- H `FY500`: realize the two horizon profiles through the two-input queue.
  obtain ⟨μ, hμ, hmap⟩ := hP.2 2 lam
  obtain ⟨ν, hν, F, hF, mF, rfl⟩ := hμ
  let : IsProbabilityMeasure (ν.map Subtype.val) := hν.1
  let : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable
  have hb (i : Fin 2) : is_two_sided_brownian_with_drift
      (fun Z : ySpaceReal 2 => (Z.1 i).1) ν 1 (lam.1 i) :=
    (brownian_map_iff ν Subtype.val measurable_subtype_coe
      (fun Z : Fin 2 → PinnedPath => (Z i).1)
      (measurable_subtype_coe.comp (measurable_pi_apply i)) 1 (lam.1 i)).mp (hν.2.2 i)
  have hi : IndepFun (fun Z : ySpaceReal 2 => (Z.1 0).1)
      (fun Z : ySpaceReal 2 => (Z.1 1).1) ν :=
    ((indep_map_iff ν Subtype.val measurable_subtype_coe
      (fun (i : Fin 2) (Z : Fin 2 → PinnedPath) => (Z i).1)
      (fun i => measurable_subtype_coe.comp (measurable_pi_apply i))).mp hν.2.1).indepFun
      (by decide : (0 : Fin 2) ≠ 1)
  -- H `inc_dist`: the centered difference has variance rate two.
  let W : ySpaceReal 2 → C(ℝ, ℝ) := fun Z => (Real.sqrt 2)⁻¹ •
    ((Z.1 1).1 - (Z.1 0).1 - linearDriftPath (differenceDrift lam))
  have hW : IsTwoSidedBrownianReal W ν := by
    simpa only [W, differenceDrift, mul_one] using
      (brownian_sum_sub_independent_provider ν _ _ 1 (lam.1 0) (lam.1 1) (hb 0) (hb 1) hi).2.1.2
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have he (Z : ySpaceReal 2) : differenceWeight β (differenceDrift lam) (W Z) =
      queueWeight β (Z.1 0) (Z.1 1) := by
    funext x
    unfold differenceWeight queueWeight
    congr 1
    change Real.sqrt 2 * β.1 * ((Real.sqrt 2)⁻¹ *
      (Z.1 1 x - Z.1 0 x - differenceDrift lam * x)) +
      differenceDrift lam * β.1 * x = β.1 * (Z.1 1 x - Z.1 0 x)
    field_simp [hsqrt]
    ring
  have hqueue (Z : ySpaceReal 2) : (F Z).1 1 - (F Z).1 0 =
      (differenceLogRatio β (T (W Z)) : C(ℝ, ℝ)) := by
    have hfirst : (F Z).1 0 = Z.1 0 := hF Z 0
    have hd := hF Z 1
    change ∃ V, V = Z.1 1 ∧ is_d β (Z.1 0) V ((F Z).1 1) at hd
    obtain ⟨V, rfl, p, hp, hd⟩ := hd
    have hpB : p.1.1 = Z.1 0 := congrArg Prod.fst hp
    have hpY : p.1.2 = Z.1 1 := congrArg Prod.snd hp
    have htail := hT (W Z) (by rw [he]; simpa only [← hpB, ← hpY] using (p.2.2 0).2.1)
    apply ContinuousMap.ext
    intro y
    rw [ContinuousMap.sub_apply, hfirst, hd y, ← hpB]
    exact queue_difference β p (T (W Z)) (fun t => by
      simpa only [he, queueWeightIntegral, hpB, hpY] using (htail t).2) y
  have mG : Measurable (fun Z : ySpaceReal 2 =>
      WholeLine.bundleProfiles (fun i => ((F Z).1 i).1)) :=
    WholeLine.continuous_bundleProfiles_provider.measurable.comp
      (measurable_forget_pinning.comp (measurable_subtype_coe.comp mF))
  have hprofiles : IdentDistrib (Cadlag.profileProjection lam.1)
      (fun Z : ySpaceReal 2 => WholeLine.bundleProfiles (fun i => ((F Z).1 i).1)) P ν := by
    refine ⟨(Cadlag.measurable_profileProjection_provider lam.1).aemeasurable, mG.aemeasurable, ?_⟩
    exact hmap.trans (Measure.map_map
      (WholeLine.continuous_bundleProfiles_provider.measurable.comp measurable_forget_pinning)
      (measurable_subtype_coe.comp mF))
  have msub : Measurable (fun f : C(ℝ, Fin 2 → ℝ) =>
      WholeLine.profileCoordinate 1 f - WholeLine.profileCoordinate 0 f) := by
    exact (ContinuousMap.continuous_postcomp (ContinuousMap.eval (1 : Fin 2))).measurable.sub
      (ContinuousMap.continuous_postcomp (ContinuousMap.eval (0 : Fin 2))).measurable
  have hout := hprofiles.comp msub
  change IdentDistrib (horizonDifference lam)
    (fun Z : ySpaceReal 2 => (F Z).1 1 - (F Z).1 0) P ν at hout
  simp only [hqueue] at hout
  exact hout.trans ((hW.identDistrib_provider hB).comp ((measurable_log_ratio β).comp mT))

private theorem measurable_half_realization (β : PositiveTemperature) (lam : ℝ) :
    ∃ H : C(ℝ, ℝ) → NonnegativeHalfIntegralPath, Measurable H ∧
      ∀ B, is_difference_half_integral β lam B (H B) := by
  -- H `inc_dist`: compact positive integrals give continuous nonnegative paths.
  let H : C(ℝ, ℝ) → NonnegativeHalfIntegralPath := fun B =>
    ⟨⟨fun y => ∫ x in 0..(y : ℝ), differenceWeight β lam B x,
      (intervalIntegral.differentiable_integral_of_continuous
        (continuous_weight β lam B)).continuous.comp continuous_subtype_val⟩,
      fun y => intervalIntegral.integral_nonneg_of_forall y.2
        (fun _ => (Real.exp_pos _).le)⟩
  refine ⟨H, ?_, fun B y => ⟨(continuous_weight β lam B).intervalIntegrable _ _, rfl⟩⟩
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  change Measurable (fun B : C(ℝ, ℝ) => ∫ x in 0..(y : ℝ), differenceWeight β lam B x)
  have he : (fun B : C(ℝ, ℝ) => ∫ x in 0..(y : ℝ), differenceWeight β lam B x) =
      (fun B : C(ℝ, ℝ) => ∫ x in Ioc 0 (y : ℝ), differenceWeight β lam B x) :=
    funext fun _ => intervalIntegral.integral_of_le y.2
  rw [he]
  have hw : Continuous (fun z : C(ℝ, ℝ) × ℝ => differenceWeight β lam z.1 z.2) := by
    unfold differenceWeight
    fun_prop
  exact (hw.measurable.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (y : ℝ)))).measurable

/-- H `thm:lambda-F`, half-line clause: splitting at zero gives the Gamma
factor independently of the entire compact-integral path. -/
theorem half_line_law (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P)
    (lam : OrderedDrifts 2) {Ω : Type u} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B Q) :
    ∃ (X : Ω → {x : ℝ // 0 < x}) (Y : Ω → NonnegativeHalfIntegralPath),
      HasLaw (fun ω => (X ω).1)
        (gammaMeasure (differenceDrift lam * β.1⁻¹) (β.1 ^ 2)⁻¹) Q ∧
      AEMeasurable Y Q ∧
      IndepFun (fun ω => (X ω).1) (fun ω => (Y ω).1) Q ∧
      (∀ᵐ ω ∂Q, is_difference_half_integral β (differenceDrift lam) (B ω) (Y ω)) ∧
      IdentDistrib (horizonHalfDifference lam)
        (fun ω => differenceGammaProfile β (X ω) (Y ω)) P Q := by
  obtain ⟨A, _, hA, hlaw⟩ := full_line_law β P hP lam Q B hB
  obtain ⟨H, mH, hH⟩ := measurable_half_realization β (differenceDrift lam)
  let X : Ω → {x : ℝ // 0 < x} := fun ω =>
    ⟨((A ω).1 0)⁻¹, inv_pos.mpr ((A ω).2 0)⟩
  let Y : Ω → NonnegativeHalfIntegralPath := fun ω => H (B ω)
  have hY (ω : Ω) : is_difference_half_integral β (differenceDrift lam) (B ω) (Y ω) := hH _
  -- H `lem:int_Gamma`: identify the reciprocal tail using its positive domain.
  have hlam : 0 < differenceDrift lam := sub_pos.mpr (lam.2 (by decide : (0 : Fin 2) < 1))
  obtain ⟨Z, hZ, hZlaw⟩ := reciprocal_exponential_functional_gamma_provider
    Q B hB β (differenceDrift lam) hlam
  have hX : ∀ᵐ ω ∂Q, (X ω).1 =
      (∫ x in Iic 0, differenceWeight β (differenceDrift lam) (B ω) x)⁻¹ := by
    filter_upwards [hA] with ω hω
    change ((A ω).1 0)⁻¹ = _
    rw [(hω 0).2]
  have hXlaw : HasLaw (fun ω => (X ω).1)
      (gammaMeasure (differenceDrift lam * β.1⁻¹) (β.1 ^ 2)⁻¹) Q := by
    apply hZlaw.congr
    filter_upwards [hX, hZ] with ω hω hz
    exact hω.trans hz.2.2.2.symm
  -- H `inc_dist`: use continuous-path versions of the opposing half-paths.
  let Bplus : Ω → C(ℝ≥0, ℝ) := fun ω =>
    ⟨fun t => B ω (t : ℝ), (B ω).continuous.comp continuous_subtype_val⟩
  let Bminus : Ω → C(ℝ≥0, ℝ) := fun ω =>
    ⟨fun t => B ω (-(t : ℝ)), (B ω).continuous.comp continuous_subtype_val.neg⟩
  have hi : IndepFun Bminus Bplus Q := by
    have h := hB.2.2.symm
    rw [IndepFun_iff_Indep] at h ⊢
    simpa only [ContinuousMap.measurableSpace_eq_iSup_comap_eval,
      MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, Bminus, Bplus, ContinuousMap.coe_mk] using h
  -- The past functional is measurable from the negative half-path alone.
  let Fminus : C(ℝ≥0, ℝ) → ℝ := fun w =>
    (∫ x in Iic 0, Real.exp (Real.sqrt 2 * β.1 * w (-x).toNNReal +
      differenceDrift lam * β.1 * x))⁻¹
  have mFminus : Measurable Fminus := by
    have hw : Continuous (fun z : C(ℝ≥0, ℝ) × ℝ =>
        Real.exp (Real.sqrt 2 * β.1 * z.1 (-z.2).toNNReal +
          differenceDrift lam * β.1 * z.2)) := by
      fun_prop
    exact (hw.measurable.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Iic 0))).measurable.inv
  have hpast : ∀ᵐ ω ∂Q, Fminus (Bminus ω) = (X ω).1 := by
    filter_upwards [hX] with ω hω
    rw [hω]
    change (∫ x in Iic 0, _)⁻¹ = _
    congr 1
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    dsimp only [Bminus, ContinuousMap.coe_mk, differenceWeight]
    rw [Real.coe_toNNReal', max_eq_left (neg_nonneg.mpr hx), neg_neg]
  -- The forward compact integrals depend measurably on the whole positive half.
  let E : C(ℝ≥0, ℝ) → C(ℝ, ℝ) := fun w =>
    ⟨fun x => w x.toNNReal, w.continuous.comp continuous_real_toNNReal⟩
  have mE : Measurable E := ContinuousMap.measurable_iff_eval.mpr fun x =>
    ContinuousMap.measurable_eval x.toNNReal
  have hfuture (ω : Ω) : (H (E (Bplus ω))).1 = (Y ω).1 := by
    apply ContinuousMap.ext
    intro y
    rw [(hH _ y).2, (hY ω y).2]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 ≤ x := (uIcc_of_le y.2 ▸ hx).1
    dsimp only [differenceWeight, E, Bplus, ContinuousMap.coe_mk]
    rw [Real.coe_toNNReal', max_eq_left hx0]
  have hind : IndepFun (fun ω => (X ω).1) (fun ω => (Y ω).1) Q :=
    (hi.comp mFminus (measurable_subtype_coe.comp (mH.comp mE))).congr hpast
      (.of_forall hfuture)
  refine ⟨X, Y, hXlaw, mH.comp_aemeasurable hB.aemeasurable_and_zero_provider.1,
    hind, .of_forall hY, ?_⟩
  -- Split the guarded cumulative integral at zero on the common full event.
  let R : C(ℝ, ℝ) → C(ℝ≥0, ℝ) := fun f =>
    ⟨fun y => f (y : ℝ), f.continuous.comp continuous_subtype_val⟩
  have mR : Measurable R := ContinuousMap.measurable_iff_eval.mpr fun y =>
    ContinuousMap.measurable_eval (y : ℝ)
  have hd := hlaw.comp mR
  change IdentDistrib (horizonHalfDifference lam)
    (fun ω => R (differenceLogRatio β (A ω))) P Q at hd
  apply hd.trans (IdentDistrib.of_ae_eq hd.aemeasurable_snd ?_)
  filter_upwards [hA] with ω hω
  apply ContinuousMap.ext
  intro y
  have hs := intervalIntegral.integral_Iic_sub_Iic (hω 0).1 (hω y).1
  rw [← (hω 0).2, ← (hω y).2, ← (hY ω y).2] at hs
  change β.1⁻¹ * Real.log ((A ω).1 y / (A ω).1 0) =
    β.1⁻¹ * Real.log (1 + ((A ω).1 0)⁻¹ * (Y ω).1 y)
  congr 2
  rw [← hs]
  field_simp [((A ω).2 0).ne']
  ring

end KPZHorizon.DifferenceLaw
