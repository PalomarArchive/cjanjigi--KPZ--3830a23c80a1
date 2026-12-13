module

public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.CghLocalFluctuationEvent
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.Topology.ContinuousMap.Compact

import GreensCDRP.Chaos.Law.Covariance
import GreensCDRP.Chaos.Positivity.Positive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Spatial stationarity for the parabolic profile in CGH, `p.locreg`.
The normalized finite-vector shear law supplies the translation reduction.
-/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- CGH `p.locreg`: the Gaussian spatial logarithm cancels the added parabola,
leaving the normalized logarithm with its exact deterministic centring. -/
theorem cghParabolicHeight_eq_normalized_log (z : PositiveGreenFunction)
    (t : Set.Ioi (0 : ℝ)) (x : ℝ) :
    cghParabolicHeight z t x = (t : ℝ) ^ (-(1 / 3 : ℝ)) *
      (Real.log (z.1 (⟨(0, 0, (t : ℝ), (t : ℝ) ^ (2 / 3 : ℝ) * x), t.2.le⟩, 1)) -
        Real.log (2 * Real.pi * (t : ℝ)) / 2 + (t : ℝ) / 24) := by
  have ht : (t : ℝ) ≠ 0 := ne_of_gt t.2
  have hs : Real.sqrt (2 * Real.pi * (t : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) t.2)).ne'
  have hz := z.2 ⟨(0, 0, (t : ℝ), (t : ℝ) ^ (2 / 3 : ℝ) * x), t.2.le⟩
  -- Expand the actual heat kernel in the installed narrow-wedge definition.
  change (t : ℝ) ^ (-(1 / 3 : ℝ)) *
    (Real.log (GreensCDRP.heat ((1 : ℝ) * t - 0)
      ((t : ℝ) ^ (2 / 3 : ℝ) * x - 0) *
      z.1 (⟨(0, 0, (1 : ℝ) * t, (t : ℝ) ^ (2 / 3 : ℝ) * x),
        (mul_pos zero_lt_one t.2).le⟩, 1)) + (1 : ℝ) * t / 24) + x ^ 2 / 2 = _
  simp only [one_mul, sub_zero]
  rw [GreensCDRP.heat, Set.indicator_of_mem t.2, mul_one,
    Real.log_mul (mul_ne_zero (inv_ne_zero hs) (Real.exp_ne_zero _)) hz.ne',
    Real.log_mul (inv_ne_zero hs) (Real.exp_ne_zero _), Real.log_inv,
    Real.log_sqrt (mul_pos (mul_pos two_pos Real.pi_pos) t.2).le, Real.log_exp]
  -- The fixed spatial scale gives t^(-1/3) (t^(2/3))² = t.
  have hscale : (t : ℝ) ^ (-(1 / 3 : ℝ)) * ((t : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul t.2.le, ← Real.rpow_add t.2]
    norm_num
  have hcancel : (t : ℝ) ^ (-(1 / 3 : ℝ)) *
      (-(((t : ℝ) ^ (2 / 3 : ℝ) * x) ^ 2) / (2 * (t : ℝ))) + x ^ 2 / 2 = 0 := by
    rw [mul_pow]
    field_simp
    nlinarith only [hscale]
  linarith only [hcancel]

/-- The continuous normalized spatial slice at the fixed CGH scale (`p.locreg`). -/
noncomputable def cghNormalizedSlice (z : GreensCDRP.NormalizedGreenFunction)
    (t : Set.Ioi (0 : ℝ)) (a : ℝ) : C(ℝ, ℝ) :=
  ⟨fun u => z (⟨(0, 0, (t : ℝ), (t : ℝ) ^ (2 / 3 : ℝ) * (a + u)), t.2.le⟩, 1),
    z.continuous.comp (by fun_prop)⟩

/-- CGH `p.locreg`: a common translation of every rescaled evaluation preserves
its joint law, by the normalized chaos shear law. -/
theorem cghNormalizedSlice_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (t : Set.Ioi (0 : ℝ)) (a : ℝ) :
    IdentDistrib (fun ω => cghNormalizedSlice (Z ω) t a)
      (fun ω => cghNormalizedSlice (Z ω) t 0) P P := by
  classical
  have hm (b : ℝ) : Measurable (fun ω => cghNormalizedSlice (Z ω) t b) :=
    (ContinuousMap.continuous_precomp
      (⟨fun u => ((⟨(0, 0, (t : ℝ), (t : ℝ) ^ (2 / 3 : ℝ) * (b + u)), t.2.le⟩ :
        ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)), by fun_prop⟩ :
        C(ℝ, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  apply PathLaws.identDistrib_continuous_of_fin_eval (hm a).aemeasurable (hm 0).aemeasurable
  intro n u
  obtain ⟨_, I, hI, hpoint⟩ := hZ
  -- The shear fixes the origin and moves the endpoint by t^(2/3) a.
  let ν : ℝ := (t : ℝ) ^ (2 / 3 : ℝ) * a / (t : ℝ)
  have he (i : Fin n) : (t : ℝ) ^ (2 / 3 : ℝ) * u i + ν * ((t : ℝ) - 0) =
      (t : ℝ) ^ (2 / 3 : ℝ) * (a + u i) := by
    dsimp [ν]
    rw [sub_zero, div_mul_cancel₀ _ (ne_of_gt t.2)]
    ring
  have hb (i : Fin n) := (hpoint 0 0 t ((t : ℝ) ^ (2 / 3 : ℝ) * u i) 1 t.2.le).1 t.2
  have ha (i : Fin n) :=
    (hpoint 0 0 t ((t : ℝ) ^ (2 / 3 : ℝ) * (a + u i)) 1 t.2.le).1 t.2
  choose V hV hZV using hb
  choose VA hVA hZVA using ha
  have hVA' (i : Fin n) : GreensCDRP.HasChaosSeriesSum P I 1
      (fun k q => GreensCDRP.rhoK k 0 (0 + ν * (0 - 0)) (t : ℝ)
        ((t : ℝ) ^ (2 / 3 : ℝ) * u i + ν * ((t : ℝ) - 0)) q /
        GreensCDRP.heat ((t : ℝ) - 0)
          (((t : ℝ) ^ (2 / 3 : ℝ) * u i + ν * ((t : ℝ) - 0)) -
            (0 + ν * (0 - 0)))) (VA i) := by
    simpa only [sub_self, mul_zero, add_zero, he] using hVA i
  have hlaw := (GreensCDRP.normalized_chaos_shear_joint_identDistrib P W I n
    (fun _ => 0) (fun _ => 0) (fun _ => t) (fun i => (t : ℝ) ^ (2 / 3 : ℝ) * u i)
    (fun _ => 1) 0 ν V VA hW (fun k _ => hI k) (fun _ => t.2) hV hVA').1
  have hleft : (fun ω i => cghNormalizedSlice (Z ω) t a (u i)) =ᵐ[P]
      (fun ω i => 1 + VA i ω) := by
    filter_upwards [ae_all_iff.mpr hZVA] with ω hω
    exact funext hω
  have hright : (fun ω i => cghNormalizedSlice (Z ω) t 0 (u i)) =ᵐ[P]
      (fun ω i => 1 + V i ω) := by
    filter_upwards [ae_all_iff.mpr hZV] with ω hω
    funext i
    simpa only [cghNormalizedSlice, ContinuousMap.coe_mk, zero_add] using hω i
  have hme (b : ℝ) : AEMeasurable (fun ω i => cghNormalizedSlice (Z ω) t b (u i)) P :=
    (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (u i)).comp (hm b)).aemeasurable
  exact (IdentDistrib.of_ae_eq (hme a) hleft).trans
    (hlaw.trans (IdentDistrib.of_ae_eq (hme 0) hright).symm)

/-- The continuous parabolic profile on the actual positive carrier;
CGH `p.locreg`, with the spatial coordinate viewed from `a`. -/
noncomputable def cghParabolicProfile (z : PositiveGreenFunction)
    (t : Set.Ioi (0 : ℝ)) (a : ℝ) : C(ℝ, ℝ) :=
  ⟨fun u => cghParabolicHeight z t (a + u), by
    simp_rw [cghParabolicHeight_eq_normalized_log]
    have hc := (cghNormalizedSlice z.1 t a).continuous.log
      (fun u => (z.2 _).ne')
    exact (hc.sub continuous_const |>.add continuous_const).const_mul _⟩

/-- CGH `p.locreg`: simultaneous positivity of the given Green field,
using the accepted common-event positivity theorem `prop:rncont`. -/
theorem cgh_green_positive_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, green_positive (Z ω) := by
  filter_upwards [GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ] with ω hω
  rintro ⟨⟨s, y, t, x⟩, h⟩
  exact hω s y t x 1 h

/-- A continuous-path version for CGH `p.locreg`. On every positive sample
this is exactly the installed parabolic profile; the zero path is used only
off the common positive event. -/
noncomputable def cghParabolicProfileVersion {Ω : Type*}
    (Z : GreensCDRP.NormalizedGreenField Ω) (t : Set.Ioi (0 : ℝ)) (a : ℝ)
    (ω : Ω) : C(ℝ, ℝ) := by
  classical
  exact if hz : green_positive (Z ω) then cghParabolicProfile ⟨Z ω, hz⟩ t a else 0

/-- The CGH `p.locreg` version preserves the actual values on the entire
common positive event, simultaneously in the spatial coordinate. -/
theorem cghParabolicProfileVersion_apply {Ω : Type*}
    (Z : GreensCDRP.NormalizedGreenField Ω) (t : Set.Ioi (0 : ℝ)) (a : ℝ)
    (ω : Ω) (hz : green_positive (Z ω)) (u : ℝ) :
    cghParabolicProfileVersion Z t a ω u = cghParabolicHeight ⟨Z ω, hz⟩ t (a + u) := by
  simp only [cghParabolicProfileVersion, dite_eq_left hz, cghParabolicProfile,
    ContinuousMap.coe_mk]

private theorem cghParabolicProfileVersion_eval_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (t : Set.Ioi (0 : ℝ)) (a u : ℝ) :
    (fun ω => cghParabolicProfileVersion Z t a ω u) =ᵐ[P]
      (fun ω => (t : ℝ) ^ (-(1 / 3 : ℝ)) *
        (Real.log (cghNormalizedSlice (Z ω) t a u) -
          Real.log (2 * Real.pi * (t : ℝ)) / 2 + (t : ℝ) / 24)) := by
  filter_upwards [cgh_green_positive_ae P W hW Z hZ] with ω hω
  rw [cghParabolicProfileVersion_apply Z t a ω hω u,
    cghParabolicHeight_eq_normalized_log]
  rfl

/-- CGH `p.locreg`: the continuous parabolic profile version is a.e.
measurable for arbitrary `P`; no completion of the sample space is needed. -/
theorem cghParabolicProfileVersion_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (t : Set.Ioi (0 : ℝ)) (a : ℝ) :
    AEMeasurable (cghParabolicProfileVersion Z t a) P := by
  apply PathLaws.aemeasurable_continuousMap_of_eval
  intro u
  have hm : Measurable (fun ω => (t : ℝ) ^ (-(1 / 3 : ℝ)) *
      (Real.log (cghNormalizedSlice (Z ω) t a u) -
        Real.log (2 * Real.pi * (t : ℝ)) / 2 + (t : ℝ) / 24)) :=
    (((Real.measurable_log.comp ((ContinuousMap.measurable_eval _).comp hZ.1)).sub_const
      _).add_const _).const_mul _
  exact hm.aemeasurable.congr
    (cghParabolicProfileVersion_eval_ae P W hW Z hZ t a u).symm

/-- CGH `p.locreg`: common spatial translation preserves the law of the
continuous parabolic profile. All evaluation points use the same shear. -/
theorem cghParabolicProfileVersion_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (t : Set.Ioi (0 : ℝ)) (a : ℝ) :
    IdentDistrib (cghParabolicProfileVersion Z t a)
      (cghParabolicProfileVersion Z t 0) P P := by
  have hm (b : ℝ) := cghParabolicProfileVersion_aemeasurable P W hW Z hZ t b
  apply PathLaws.identDistrib_continuous_of_fin_eval (hm a) (hm 0)
  intro n u
  have hlaw := (cghNormalizedSlice_identDistrib P W hW Z hZ t a).comp
    (measurable_pi_iff.mpr fun i : Fin n =>
      (((Real.measurable_log.comp (ContinuousMap.measurable_eval (u i))).sub_const
        (Real.log (2 * Real.pi * (t : ℝ)) / 2)).add_const ((t : ℝ) / 24)).const_mul
          ((t : ℝ) ^ (-(1 / 3 : ℝ))))
  have he (b : ℝ) : (fun ω i => cghParabolicProfileVersion Z t b ω (u i)) =ᵐ[P]
      (fun ω i => (t : ℝ) ^ (-(1 / 3 : ℝ)) *
        (Real.log (cghNormalizedSlice (Z ω) t b (u i)) -
          Real.log (2 * Real.pi * (t : ℝ)) / 2 + (t : ℝ) / 24)) := by
    filter_upwards [ae_all_iff.mpr
      (fun i => cghParabolicProfileVersion_eval_ae P W hW Z hZ t b (u i))] with ω hω
    exact funext hω
  have hme (b : ℝ) : AEMeasurable
      (fun ω i => cghParabolicProfileVersion Z t b ω (u i)) P :=
    (measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval (u i)).comp_aemeasurable (hm b)
  exact (IdentDistrib.of_ae_eq (hme a) (he a)).trans
    (hlaw.trans (IdentDistrib.of_ae_eq (hme 0) (he 0)).symm)

private noncomputable def cghPathIncrement (ε : Set.Ioc (0 : ℝ) 1)
    (f : C(ℝ, ℝ)) : C(Set.Icc (0 : ℝ) (ε : ℝ), ℝ) :=
  ⟨fun u => f u - f 0, (f.continuous.comp continuous_subtype_val).sub continuous_const⟩

private theorem continuous_cghPathIncrement (ε : Set.Ioc (0 : ℝ) 1) :
    Continuous (cghPathIncrement ε) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_eval.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).sub
      ((continuous_eval_const 0).comp continuous_fst)

private theorem cghLocalOscillation_eq_norm (z : PositiveGreenFunction)
    (t : Set.Ioi (0 : ℝ)) (ε : Set.Ioc (0 : ℝ) 1) (x : ℝ) :
    cghLocalOscillation z t ε x = ‖cghPathIncrement ε (cghParabolicProfile z t x)‖ := by
  rw [cghLocalOscillation, ContinuousMap.norm_eq_iSup_norm, iSup]
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hshift : x + (w - x) = w := by ring
    refine ⟨⟨w - x, ⟨sub_nonneg.mpr hw.1, ?_⟩⟩, ?_⟩
    · linarith only [hw.2]
    · simp only [cghPathIncrement, cghParabolicProfile, ContinuousMap.coe_mk,
        Real.norm_eq_abs, hshift, add_zero]
  · rintro ⟨u, rfl⟩
    refine ⟨x + u, ⟨le_add_of_nonneg_right u.2.1, by linarith only [u.2.2]⟩, ?_⟩
    simp only [cghPathIncrement, cghParabolicProfile, ContinuousMap.coe_mk,
      Real.norm_eq_abs, add_zero]

private def cghPathEvent (ε : Set.Ioc (0 : ℝ) 1) (s : ℝ≥0) : Set C(ℝ, ℝ) :=
  {f | (s : ℝ) * Real.sqrt (ε : ℝ) ≤ ‖cghPathIncrement ε f‖ ∧
    (-(s : ℝ) / 4 ≤ f ((ε : ℝ) - 2) ∧ f ((ε : ℝ) - 2) ≤ (s : ℝ) / 4) ∧
    (-(s : ℝ) / 4 ≤ f 0 ∧ f 0 ≤ (s : ℝ) / 4) ∧
    (-(s : ℝ) / 4 ≤ f ε ∧ f ε ≤ (s : ℝ) / 4) ∧
    (-(s : ℝ) / 4 ≤ f 2 ∧ f 2 ≤ (s : ℝ) / 4)}

private theorem measurableSet_cghPathEvent (ε : Set.Ioc (0 : ℝ) 1) (s : ℝ≥0) :
    MeasurableSet (cghPathEvent ε s) := by
  have hg (u : ℝ) : MeasurableSet {f : C(ℝ, ℝ) |
      -(s : ℝ) / 4 ≤ f u ∧ f u ≤ (s : ℝ) / 4} :=
    (measurableSet_le measurable_const (ContinuousMap.measurable_eval u)).inter
      (measurableSet_le (ContinuousMap.measurable_eval u) measurable_const)
  exact (measurableSet_le measurable_const
    (continuous_cghPathIncrement ε).measurable.norm).inter
      ((hg _).inter ((hg _).inter ((hg _).inter (hg _))))

private theorem cghParabolicProfile_mem_pathEvent_iff (z : PositiveGreenFunction)
    (t : Set.Ioi (0 : ℝ)) (ε : Set.Ioc (0 : ℝ) 1) (s : ℝ≥0) (x : ℝ) :
    cghParabolicProfile z t x ∈ cghPathEvent ε s ↔
      (s : ℝ) * Real.sqrt (ε : ℝ) ≤ cghLocalOscillation z t ε x ∧
        z ∈ cghGoodEvent t ε s x := by
  rw [cghLocalOscillation_eq_norm]
  have hshift : x + ((ε : ℝ) - 2) = x + (ε : ℝ) - 2 := by ring
  simp only [cghPathEvent, cghGoodEvent, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, cghParabolicProfile,
    ContinuousMap.coe_mk, hshift, add_zero]

private theorem cghLocalFluctuationEvent_ae_eq_pathEvent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (t : Set.Ioi (0 : ℝ)) (ε : Set.Ioc (0 : ℝ) 1) (s : ℝ≥0) (x : ℝ) :
    cghLocalFluctuationEvent Z t ε s x =ᵐ[P]
      cghParabolicProfileVersion Z t x ⁻¹' cghPathEvent ε s := by
  filter_upwards [cgh_green_positive_ae P W hW Z hZ] with ω hω
  simp only [cghLocalFluctuationEvent, Set.mem_ofPred_eq, Set.mem_preimage,
    cghParabolicProfileVersion, dite_eq_left hω, cghParabolicProfile_mem_pathEvent_iff]
  apply propext
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hω, h⟩⟩

/-- CGH `p.locreg`: the exact local fluctuation event is null measurable
under arbitrary `P`, hence a.e. equal to a measurable event. -/
theorem nullMeasurableSet_cghLocalFluctuationEvent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (t : Set.Ioi (0 : ℝ)) (ε : Set.Ioc (0 : ℝ) 1) (s : ℝ≥0) (x : ℝ) :
    NullMeasurableSet (cghLocalFluctuationEvent Z t ε s x) P := by
  exact ((cghParabolicProfileVersion_aemeasurable P W hW Z hZ t x).nullMeasurableSet_preimage
    (measurableSet_cghPathEvent ε s)).congr
      (cghLocalFluctuationEvent_ae_eq_pathEvent P W hW Z hZ t ε s x).symm

/-- CGH `p.locreg`, initial translation reduction: the probability of the
local oscillation with the exact four-point guard is independent of its centre. -/
theorem measure_cghLocalFluctuationEvent_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (t : Set.Ioi (0 : ℝ)) (ε : Set.Ioc (0 : ℝ) 1) (s : ℝ≥0) (x : ℝ) :
    P (cghLocalFluctuationEvent Z t ε s x) =
      P (cghLocalFluctuationEvent Z t ε s 0) := by
  -- Translate both the compact interval and all four guard evaluations.
  rw [measure_congr (cghLocalFluctuationEvent_ae_eq_pathEvent P W hW Z hZ t ε s x),
    measure_congr (cghLocalFluctuationEvent_ae_eq_pathEvent P W hW Z hZ t ε s 0)]
  -- One continuous-path law controls the whole event, without independence.
  exact (cghParabolicProfileVersion_identDistrib P W hW Z hZ t x).measure_mem_eq
    (measurableSet_cghPathEvent ε s)

/-- CGH `p.locreg`: the exact fluctuation event has the same measure as the
four-guard event for the height version in `cgh_first_curve_dominates_free_bridge`. -/
theorem measure_cghLocalFluctuationEvent_eq_height_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (t : Set.Ioi (0 : ℝ)) (H : Ω → C(ℝ, ℝ))
    (hH : ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
      ∀ x : ℝ, H ω x = cghScaledHeight ⟨Z ω, hz⟩ t ⟨1, zero_lt_one⟩ x)
    (ε : Set.Ioc (0 : ℝ) 1) (s : ℝ≥0) :
    P (cghLocalFluctuationEvent Z t ε s 0) =
      P {ω | (∃ u ∈ Set.Icc (0 : ℝ) (ε : ℝ),
          (s : ℝ) * Real.sqrt (ε : ℝ) ≤
            |(H ω u + u ^ 2 / 2) - (H ω 0 + 0 ^ 2 / 2)|) ∧
        (-(s : ℝ) / 4 ≤ H ω ((ε : ℝ) - 2) + ((ε : ℝ) - 2) ^ 2 / 2 ∧
          H ω ((ε : ℝ) - 2) + ((ε : ℝ) - 2) ^ 2 / 2 ≤ (s : ℝ) / 4) ∧
        (-(s : ℝ) / 4 ≤ H ω 0 + 0 ^ 2 / 2 ∧
          H ω 0 + 0 ^ 2 / 2 ≤ (s : ℝ) / 4) ∧
        (-(s : ℝ) / 4 ≤ H ω ε + (ε : ℝ) ^ 2 / 2 ∧
          H ω ε + (ε : ℝ) ^ 2 / 2 ≤ (s : ℝ) / 4) ∧
        (-(s : ℝ) / 4 ≤ H ω 2 + 2 ^ 2 / 2 ∧
          H ω 2 + 2 ^ 2 / 2 ≤ (s : ℝ) / 4)} := by
  rw [measure_congr (cghLocalFluctuationEvent_ae_eq_pathEvent P W hW Z hZ t ε s 0)]
  apply measure_congr
  filter_upwards [hH] with ω hω
  obtain ⟨hz, hh⟩ := hω
  -- Identify both profile versions simultaneously on the positive sample.
  have hf (x : ℝ) : cghParabolicProfileVersion Z t 0 ω x = H ω x + x ^ 2 / 2 := by
    rw [cghParabolicProfileVersion_apply Z t 0 ω hz x, zero_add, hh x]
    rfl
  -- Compactness gives an attained maximum of the absolute increment.
  let f := cghParabolicProfileVersion Z t 0 ω
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ⟨le_rfl, ε.2.1.le⟩⟩ ((f.continuous.sub continuous_const).abs.continuousOn)
  have hnorm : ‖cghPathIncrement ε f‖ = |f u - f 0| := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (abs_nonneg _)).2
      intro v
      simpa only [cghPathIncrement, ContinuousMap.coe_mk, Real.norm_eq_abs, Pi.sub_apply, Set.mem_ofPred_eq] using hmax v.2
    · simpa only [cghPathIncrement, ContinuousMap.coe_mk, Real.norm_eq_abs] using
        (cghPathIncrement ε f).norm_coe_le_norm ⟨u, hu⟩
  have hinc : ((s : ℝ) * Real.sqrt (ε : ℝ) ≤ ‖cghPathIncrement ε f‖) ↔
      ∃ v ∈ Set.Icc (0 : ℝ) (ε : ℝ),
        (s : ℝ) * Real.sqrt (ε : ℝ) ≤ |f v - f 0| := by
    constructor
    · intro h
      exact ⟨u, hu, hnorm ▸ h⟩
    · rintro ⟨v, hv, h⟩
      exact h.trans (by simpa only [cghPathIncrement, ContinuousMap.coe_mk, Real.norm_eq_abs]
        using (cghPathIncrement ε f).norm_coe_le_norm ⟨v, hv⟩)
  -- Preserve the four guards while replacing every evaluation by the height version.
  dsimp only [f] at hinc
  simp only [Set.mem_preimage, cghPathEvent, Set.mem_ofPred_eq, hinc, hf]


end KPZErgodicity

end
