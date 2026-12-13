module

public import KPZInvariance.Frozen.BI.K8FirstMeeting.PairOnReal
public import KPZInvariance.Frozen.BI.K8FirstMeeting.PreMeetingJ
public import KPZInvariance.Frozen.BI.K8FirstMeeting.PostMeetingJ
public import KPZInvariance.Frozen.BI.K8FirstMeeting.MeetingSwapPair
public import KPZInvariance.Frozen.BI.K8FirstMeeting.ReferencePairLaw
public import KPZInvariance.Frozen.BI.K8FirstMeeting.PolymerPairLaw
public import KPZInvariance.Frozen.BI.K8FirstMeeting.PairPathWeight
public import KPZInvariance.Frozen.BI.K8FirstMeeting.FirstMeetingDomain
public import KPZInvariance.Frozen.BI.K8FirstMeeting.FirstMeetingNumerator
public import KPZInvariance.Frozen.BI.K8FirstMeeting.SupportEntryStopLeFirstMeetingStop
public import KPZInvariance.Cancellation.FirstMeetingStops
public import KPZInvariance.Cancellation.PathFunctional
public import KPZInvariance.Mollified.Regularity
public import PathLaws.Brownian.FirstMeetingSwap
public import Mathlib.MeasureTheory.Measure.Comap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-! ### Literal definitions, [BI-4.1] -/











private theorem cappedHit_characterization {T : ℝ≥0} (D : C(Iic T, ℝ))
    (S : Set ℝ) (hS : IsClosed S) :
    let X := fun (u : ℝ≥0) (_ : Unit) => D ⟨min u T, min_le_right u T⟩
    let r : Iic T := ⟨hittingBtwn X S 0 T (), by
      change hittingBtwn X S 0 T () ≤ T
      exact hittingBtwn_le ()⟩
    (∀ v : ℝ≥0, v < T → (r.1 ≤ v ↔ ∃ u : Iic T, u.1 ≤ v ∧ D u ∈ S)) ∧
    (r.1 = T ↔ ∀ u : Iic T, u.1 < T → D u ∉ S) ∧
    ((∃ u : Iic T, D u ∈ S) → D r ∈ S) ∧
    (D ⟨0, T.2⟩ ∈ S → r.1 = 0) := by
  let X := fun (u : ℝ≥0) (_ : Unit) => D ⟨min u T, min_le_right u T⟩
  have hc : Continuous (fun u => X u ()) :=
    D.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)
  have hx (u : Iic T) : X u.1 () = D u := by
    exact congrArg D (Subtype.ext (min_eq_left u.2))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    -- Closed-target attainment identifies sublevels below the cap.
    rw [PathLaws.hittingBtwn_le_iff_of_isClosed_provider X S T v () hS hc hv]
    constructor
    · rintro ⟨u, hu, hm⟩
      refine ⟨⟨u, hu.trans hv.le⟩, hu, ?_⟩
      exact (hx ⟨u, hu.trans hv.le⟩) ▸ hm
    · rintro ⟨u, hu, hm⟩
      exact ⟨u.1, hu, (hx u).symm ▸ hm⟩
  · -- A cap value excludes precisely the strictly earlier hits.
    rw [PathLaws.hittingBtwn_eq_end_iff_of_isClosed_provider X S T () hS hc]
    constructor
    · intro hn u hu hm
      exact hn ⟨u.1, hu, (hx u).symm ▸ hm⟩
    · intro hn ⟨u, hu, hm⟩
      exact hn ⟨u, hu.le⟩ hu ((hx ⟨u, hu.le⟩) ▸ hm)
  · rintro ⟨u, hu⟩
    -- A nonempty closed hit set attains its minimum, including at the cap.
    have hm := PathLaws.hittingBtwn_mem_of_isClosed_provider X S T () hS hc
      ⟨u.1, u.2, (hx u).symm ▸ hu⟩
    have hcap : hittingBtwn X S 0 T () ≤ T := hittingBtwn_le ()
    change D ⟨min (hittingBtwn X S 0 T ()) T, _⟩ ∈ S at hm
    simpa only [min_eq_left hcap] using hm
  · intro hm
    -- Initial membership forces the minimum to be zero.
    exact PathLaws.hittingBtwn_eq_zero_of_mem_provider X S T ()
      (by
        change D ⟨min (0 : ℝ≥0) T, _⟩ ∈ S
        simpa only [min_eq_left (show (0 : ℝ≥0) ≤ T from zero_le)] using hm)

/-- Exact support entry: observed sublevels, the cap convention, attainment
when there is a hit through the cap, and initial support membership; [BI-4.1]. -/
theorem supportEntryStop_characterization_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (∀ v : ℝ≥0, v < T → ((supportEntryStop φ ε p).1 ≤ v ↔
      ∃ u : Iic T, u.1 ≤ v ∧ pathDifference p.1 p.2 u ∈ tsupport (φ.covariance ε))) ∧
    ((supportEntryStop φ ε p).1 = T ↔
      ∀ u : Iic T, u.1 < T → pathDifference p.1 p.2 u ∉ tsupport (φ.covariance ε)) ∧
    ((∃ u : Iic T, pathDifference p.1 p.2 u ∈ tsupport (φ.covariance ε)) →
      pathDifference p.1 p.2 (supportEntryStop φ ε p) ∈ tsupport (φ.covariance ε)) ∧
    (pathDifference p.1 p.2 ⟨0, T.2⟩ ∈ tsupport (φ.covariance ε) →
      (supportEntryStop φ ε p).1 = 0) := by
  exact cappedHit_characterization (pathDifference p.1 p.2)
    (tsupport (φ.covariance ε)) isClosed_closure

/-- Exact meeting has the same first-hit, empty-hit and endpoint conventions;
initial equality gives both stops zero, including T = 0; [BI-4.1]. -/
theorem firstMeetingStop_characterization_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (∀ v : ℝ≥0, v < T → ((firstMeetingStop p).1 ≤ v ↔
      ∃ u : Iic T, u.1 ≤ v ∧ pathDifference p.1 p.2 u = 0)) ∧
    ((firstMeetingStop p).1 = T ↔
      ∀ u : Iic T, u.1 < T → pathDifference p.1 p.2 u ≠ 0) ∧
    ((∃ u : Iic T, pathDifference p.1 p.2 u = 0) →
      pathDifference p.1 p.2 (firstMeetingStop p) = 0) ∧
    (pathDifference p.1 p.2 ⟨0, T.2⟩ = 0 →
      (supportEntryStop φ ε p).1 = 0 ∧ (firstMeetingStop p).1 = 0) := by
  have h := cappedHit_characterization (pathDifference p.1 p.2) {0} isClosed_singleton
  have hfirst :
      (∀ v : ℝ≥0, v < T → ((firstMeetingStop p).1 ≤ v ↔
        ∃ u : Iic T, u.1 ≤ v ∧ pathDifference p.1 p.2 u = 0)) ∧
      ((firstMeetingStop p).1 = T ↔
        ∀ u : Iic T, u.1 < T → pathDifference p.1 p.2 u ≠ 0) ∧
      ((∃ u : Iic T, pathDifference p.1 p.2 u = 0) →
        pathDifference p.1 p.2 (firstMeetingStop p) = 0) ∧
      (pathDifference p.1 p.2 ⟨0, T.2⟩ = 0 → (firstMeetingStop p).1 = 0) := by
    simp only [mem_singleton_iff] at h
    exact h
  refine ⟨hfirst.1, hfirst.2.1, hfirst.2.2.1, ?_⟩
  intro hz
  have ht := hfirst.2.2.2 hz
  have hs : (supportEntryStop φ ε p).1 = 0 := by
    apply le_antisymm _ zero_le
    calc
      (supportEntryStop φ ε p).1 ≤ (firstMeetingStop p).1 :=
        supportEntryStop_le_firstMeetingStop φ ε p
      _ = 0 := ht
  exact ⟨hs, ht⟩

/-- The covariance vanishes strictly before support entry. Its stopped
mask is zero almost everywhere in time, including the entry endpoint;
[BI-4.1], with the interval convention of [BI-3.4a]. -/
theorem covariance_before_supportEntry_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (∀ v : Iic T, v < supportEntryStop φ ε p →
      φ.covariance ε (pathDifference p.1 p.2 v) = 0) ∧
    ∀ᵐ v ∂PathLaws.occupationTimeMeasure T,
      (if 0 < v.1 ∧ v ≤ supportEntryStop φ ε p then
        φ.covariance ε (pathDifference p.1 p.2 v) else 0) = 0 := by
  have hbefore (v : Iic T) (hv : v < supportEntryStop φ ε p) :
      φ.covariance ε (pathDifference p.1 p.2 v) = 0 := by
    -- Any support hit bounds the support-entry infimum from above.
    have hn : pathDifference p.1 p.2 v ∉ tsupport (φ.covariance ε) := by
      intro hm
      have hle : (supportEntryStop φ ε p).1 ≤ v.1 := by
        exact ((supportEntryStop_characterization_provider φ ε p).1 v.1
          (lt_of_lt_of_le hv (supportEntryStop φ ε p).2)).2 ⟨v, le_rfl, hm⟩
      exact hv.not_ge hle
    exact image_eq_zero_of_notMem_tsupport hn
  refine ⟨hbefore, ?_⟩
  -- The sole possible endpoint is a null singleton for Lebesgue time.
  filter_upwards [(PathLaws.occupationTimeMeasure T).ae_ne (supportEntryStop φ ε p)] with v hv
  split_ifs with hm
  · exact hbefore v (lt_of_le_of_ne hm.2 hv)
  · rfl

/-- Both literal capped stops are stopping times in the joint reference
natural filtration, before any environment tilt; [BI-4.1]. -/
theorem firstMeeting_stoppingTimes_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) (x : Fin 2 → ℝ) :
    IsStoppingTime (PathLaws.brownianVectorNaturalFiltration (ι := Fin 2))
      (fun w => ((supportEntryStop φ ε
        (pairOnReal (PathLaws.translatedVectorPathOn T x w))).1 : WithTop ℝ≥0)) ∧
    IsStoppingTime (PathLaws.brownianVectorNaturalFiltration (ι := Fin 2))
      (fun w => ((firstMeetingStop
        (pairOnReal (PathLaws.translatedVectorPathOn T x w))).1 : WithTop ℝ≥0)) := by
  let Z (u : ℝ≥0) (w : Fin 2 → C(ℝ≥0, ℝ)) :=
    x 1 + w 1 (min u T) - (x 0 + w 0 (min u T))
  have hZ (w : Fin 2 → C(ℝ≥0, ℝ)) : Continuous (fun u => Z u w) :=
    (continuous_const.add ((w 1).continuous.comp (continuous_id.min continuous_const))).sub
      (continuous_const.add ((w 0).continuous.comp (continuous_id.min continuous_const)))
  have hA : Adapted (PathLaws.brownianVectorNaturalFiltration (ι := Fin 2)) Z := by
    intro u
    exact (measurable_const.add
      (PathLaws.FirstMeetingSwapAux.measurable_eval_past 1 _ u (min_le_left _ _))).sub
      (measurable_const.add
        (PathLaws.FirstMeetingSwapAux.measurable_eval_past 0 _ u (min_le_left _ _)))
  -- Both are literal closed-target hits of the same observed difference.
  constructor
  · exact PathLaws.isStoppingTime_hittingBtwn_of_continuous_provider
      _ Z (tsupport (φ.covariance ε)) T isClosed_closure hZ hA
  · exact PathLaws.isStoppingTime_hittingBtwn_of_continuous_provider
      _ Z {0} T isClosed_singleton hZ hA

/-- Measurability of a closed-target hit on reference pairs; [BI-4.1]. -/
theorem measurable_pairHit (T : ℝ≥0) (S : Set ℝ) (hS : IsClosed S) :
    Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      hittingBtwn (fun (u : ℝ≥0) q => pathDifference q.1 q.2
        ⟨min u T, min_le_right u T⟩) S 0 T p) := by
  let Z := fun (u : ℝ≥0) (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
    C(Icc (0 : ℝ) (T : ℝ), ℝ)) =>
    pathDifference p.1 p.2 ⟨min u T, min_le_right u T⟩
  have hZ (p) : Continuous (fun u => Z u p) :=
    (pathDifference p.1 p.2).continuous.comp
      ((continuous_id.min continuous_const).subtype_mk _)
  have hA : Adapted (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)))) Z := by
    intro u
    change Measurable (Z u)
    exact (ContinuousMap.measurable_eval _).comp
      (pathDifference_continuous_provider T).measurable
  -- Full-observation stopping-time measurability gives the actual capped hit.
  have hstop := PathLaws.isStoppingTime_hittingBtwn_of_continuous_provider
    ⊤ Z S T hS hZ hA
  have hm := hstop.measurable'.untopD 0
  dsimp only [WithTop.untopD_coe] at hm
  exact hm

private theorem measurable_pathFunctionalJ_endpoints (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0)
    (a b : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) → Iic T)
    (ha : Measurable a) (hb : Measurable b) (hab : ∀ p, a p ≤ b p) :
    Measurable (fun p => pathFunctionalJ φ ε (pathDifference p.1 p.2)
      (a p) ⟨b p, hab p⟩) := by
  -- Joint measurability of J applies to any measurable ordered endpoints.
  let e := fun p => (⟨(a p, b p), hab p⟩ : {q : Iic T × Iic T // q.1 ≤ q.2})
  have he : Measurable e := (ha.prodMk hb).subtype_mk
  have hg := (pathDifference_continuous_provider T).measurable.prodMk he
  have hcomp := (pathFunctionalJ_measurable_provider φ ε T).comp hg
  convert hcomp using 1
  rfl

/-- The retained stopped functional is measurable in the pair, as needed
to square the numerator in [BI-4.4]; [BI-4.1]. -/
theorem preMeetingJ_measurable_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) :
    Measurable (preMeetingJ φ ε (T := T)) := by
  have hs : Measurable (supportEntryStop φ ε (T := T)) :=
    (measurable_pairHit T (tsupport (φ.covariance ε)) isClosed_closure).subtype_mk
  have ht : Measurable (firstMeetingStop (T := T)) :=
    (measurable_pairHit T {0} isClosed_singleton).subtype_mk
  exact measurable_pathFunctionalJ_endpoints φ ε T _ _ hs ht
    (supportEntryStop_le_firstMeetingStop φ ε)

/-- Reindexing of the continuous reference pair in [BI-4.1]. -/
theorem pairOnNNReal_pairOnReal {T : ℝ≥0} (w : Fin 2 → C(Iic T, ℝ)) :
    pairOnNNReal (pairOnReal w) = w := by
  funext i
  fin_cases i <;> rfl

/-- Reindexing of the continuous reference pair in [BI-4.1]. -/
theorem pairOnReal_pairOnNNReal {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    pairOnReal (pairOnNNReal p) = p := by
  rfl

private theorem firstMeetingStop_swap {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    firstMeetingStop (meetingSwapPair p) = firstMeetingStop p := by
  apply Subtype.ext
  change PathLaws.firstMeetingTime T
    (pairOnNNReal (pairOnReal (PathLaws.firstMeetingSwap T (pairOnNNReal p)))) = _
  rw [pairOnNNReal_pairOnReal, PathLaws.firstMeetingTime_firstMeetingSwap_provider]
  rfl

/-- Oddness of the literal suffix functional after meeting; [BI-4.1]. -/
theorem postMeetingJ_meetingSwapPair_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    postMeetingJ φ ε (meetingSwapPair p) = -postMeetingJ φ ε p := by
  classical
  have ht := firstMeetingStop_swap p
  change pathFunctionalJ φ ε (pathDifference (meetingSwapPair p).1 (meetingSwapPair p).2)
      (firstMeetingStop (meetingSwapPair p))
      ⟨⟨T, le_rfl⟩, (firstMeetingStop (meetingSwapPair p)).2⟩ =
    -pathFunctionalJ φ ε (pathDifference p.1 p.2) (firstMeetingStop p)
      ⟨⟨T, le_rfl⟩, (firstMeetingStop p).2⟩
  rw [ht]
  by_cases hcap : (firstMeetingStop p).1 = T
  · -- The cap leaves an empty suffix.
    have he : firstMeetingStop p = (⟨T, le_rfl⟩ : Iic T) := Subtype.ext hcap
    have hb : (⟨⟨T, le_rfl⟩, (firstMeetingStop p).2⟩ :
        {v : Iic T // firstMeetingStop p ≤ v}) = ⟨firstMeetingStop p, le_rfl⟩ :=
      Subtype.ext he.symm
    rw [hb, pathFunctionalJ_self_provider, pathFunctionalJ_self_provider, neg_zero]
  · have hlt : (firstMeetingStop p).1 < T :=
      lt_of_le_of_ne (firstMeetingStop p).2 hcap
    -- Closed-target attainment gives equality at the meeting endpoint.
    have hz : pathDifference p.1 p.2 (firstMeetingStop p) = 0 := by
      obtain ⟨u, _, hu⟩ := ((firstMeetingStop_characterization_provider φ ε p).1
        (firstMeetingStop p).1 hlt).mp le_rfl
      exact (firstMeetingStop_characterization_provider φ ε p).2.2.1 ⟨u, hu⟩
    have hd (v : Iic T) (hv : v ∈ Icc (firstMeetingStop p) ⟨T, le_rfl⟩) :
        pathDifference (meetingSwapPair p).1 (meetingSwapPair p).2 v =
          (-pathDifference p.1 p.2) v := by
      have hswap := PathLaws.firstMeetingSwap_difference_provider T (pairOnNNReal p) v
      change pathDifference (meetingSwapPair p).1 (meetingSwapPair p).2 v =
        (if v.1 ≤ (firstMeetingStop p).1 then pathDifference p.1 p.2 v
          else -(pathDifference p.1 p.2 v)) at hswap
      rw [hswap]
      by_cases hle : v.1 ≤ (firstMeetingStop p).1
      · have he : v = firstMeetingStop p := Subtype.ext (le_antisymm hle hv.1)
        rw [ite_eq_left hle]
        change pathDifference p.1 p.2 v = -(pathDifference p.1 p.2 v)
        rw [he, hz, neg_zero]
      · simp only [ite_eq_right hle, ContinuousMap.neg_apply]
    rw [pathFunctionalJ_congr_provider φ ε _ _ _ _ hd]
    exact pathFunctionalJ_neg_provider φ ε _ _ _

/-- Reindexing of the continuous reference pair in [BI-4.1]. -/
theorem measurable_pairOnReal (T : ℝ≥0) : Measurable (pairOnReal (T := T)) := by
  apply Measurable.prodMk
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    change Measurable (fun w : Fin 2 → C(Iic T, ℝ) => w 0 ⟨⟨v.1, v.2.1⟩, v.2.2⟩)
    exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply (0 : Fin 2))
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    change Measurable (fun w : Fin 2 → C(Iic T, ℝ) => w 1 ⟨⟨v.1, v.2.1⟩, v.2.2⟩)
    exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply (1 : Fin 2))

/-- Reindexing of the continuous reference pair in [BI-4.1]. -/
theorem measurable_pairOnNNReal (T : ℝ≥0) : Measurable (pairOnNNReal (T := T)) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    change Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      p.1 ⟨v.1, v.1.2, v.2⟩)
    exact (ContinuousMap.measurable_eval _).comp measurable_fst
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    change Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      p.2 ⟨v.1, v.1.2, v.2⟩)
    exact (ContinuousMap.measurable_eval _).comp measurable_snd

/-- Reindexing of the continuous reference pair in [BI-4.1]. -/
theorem map_translatedPair (T : ℝ≥0) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    (Measure.pi (fun _ : Fin 2 => ν.1.toMeasure)).map
      (fun w => pairOnReal (PathLaws.translatedVectorPathOn T x w)) = referencePairLaw ν T x := by
  have h0 := PathLaws.measurable_segment T (x 0)
  have h1 := PathLaws.measurable_segment T (x 1)
  have hraw := measurePreserving_finTwoArrow ν.1.toMeasure
  change _ = (ν.1.toMeasure.map (PathLaws.brownianSegment T (x 0))).prod
    (ν.1.toMeasure.map (PathLaws.brownianSegment T (x 1)))
  rw [Measure.map_prod_map _ _ h0 h1, ← hraw.map_eq,
    Measure.map_map (h0.prodMap h1) hraw.measurable]
  rfl

/-- The actual reference law is preserved by P5's transported suffix swap,
including equal starts and an empty suffix at the cap; [BI-4.1]. -/
theorem measurePreserving_meetingSwapPair_provider (T : ℝ≥0) (ν : StandardWienerLaw)
    (x : Fin 2 → ℝ) :
    MeasurePreserving (meetingSwapPair (T := T))
      (referencePairLaw ν T x) (referencePairLaw ν T x) := by
  let μ := Measure.pi (fun _ : Fin 2 => ν.1.toMeasure)
  let q := PathLaws.translatedVectorPathOn T x
  have mq : Measurable q := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    change Measurable (fun w : Fin 2 → C(ℝ≥0, ℝ) => x i + w i v.1)
    exact measurable_const.add ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))
  have hs := PathLaws.measurePreserving_firstMeetingSwap_provider T μ
    (PathLaws.isBrownianVectorOn_pi_provider (fun _ : Fin 2 => ν.1) (fun _ => ν.2) (T + T)) x
  have mr := measurable_pairOnReal T
  have ma := measurable_pairOnNNReal T
  have mm : Measurable (meetingSwapPair (T := T)) :=
    mr.comp ((PathLaws.measurable_firstMeetingSwap_provider T).comp ma)
  refine ⟨mm, ?_⟩
  -- Conjugate P5's law preservation by the two inverse reindexings.
  rw [← map_translatedPair T ν x]
  change (μ.map (pairOnReal ∘ q)).map meetingSwapPair = μ.map (pairOnReal ∘ q)
  rw [← Measure.map_map mr mq]
  rw [Measure.map_map mm mr]
  have heq : meetingSwapPair ∘ pairOnReal =
      pairOnReal ∘ PathLaws.firstMeetingSwap T := by
    funext w
    change pairOnReal (PathLaws.firstMeetingSwap T (pairOnNNReal (pairOnReal w))) = _
    rw [pairOnNNReal_pairOnReal]
    rfl
  rw [heq, ← Measure.map_map mr (PathLaws.measurable_firstMeetingSwap_provider T), hs.map_eq]

/-- The translated reference pair is measurable; [BI-4.1]. -/
theorem measurable_translatedPair (T : ℝ≥0) (x : Fin 2 → ℝ) :
    Measurable (fun w => pairOnReal (PathLaws.translatedVectorPathOn T x w)) := by
  have h : Measurable (fun w : Fin 2 → C(ℝ≥0, ℝ) =>
      (PathLaws.brownianSegment T (x 0) (w 0), PathLaws.brownianSegment T (x 1) (w 1))) :=
    ((PathLaws.measurable_segment T (x 0)).comp
    (measurable_pi_apply (0 : Fin 2))).prodMk
    ((PathLaws.measurable_segment T (x 1)).comp (measurable_pi_apply (1 : Fin 2)))
  convert h using 1
  rfl

/-- Measurability of the literal pre-entry functional; [BI-4.1]. -/
theorem measurable_preEntryJ (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) :
    Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩
        ⟨supportEntryStop φ ε p, (supportEntryStop φ ε p).1.2⟩) := by
  have hs : Measurable (supportEntryStop φ ε (T := T)) :=
    (measurable_pairHit T (tsupport (φ.covariance ε)) isClosed_closure).subtype_mk
  exact measurable_pathFunctionalJ_endpoints φ ε T _ _ measurable_const hs
    (fun p => show (0 : ℝ≥0) ≤ (supportEntryStop φ ε p).1 from zero_le)

/-- Suffix exchange preserves the sum of any common position observable; [BI-4.1]. -/
theorem meetingSwapPair_observable_sum {E : Type*} [AddCommMonoid E] {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (f : ℝ → E) (v : Icc (0 : ℝ) (T : ℝ)) :
    f ((meetingSwapPair p).1 v) + f ((meetingSwapPair p).2 v) = f (p.1 v) + f (p.2 v) := by
  exact PathLaws.firstMeetingSwap_observable_sum_provider T (pairOnNNReal p)
    (fun _ => f) ⟨⟨v.1, v.2.1⟩, v.2.2⟩

/-- Suffix exchange preserves the sum of the literal forcing kernels; [BI-4.1]. -/
theorem meetingSwapPair_kernel_sum (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    pathKernel φ ε s T (meetingSwapPair p).1 + pathKernel φ ε s T (meetingSwapPair p).2 =
      pathKernel φ ε s T p.1 + pathKernel φ ε s T p.2 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (pathKernel φ ε s T (meetingSwapPair p).1)
    (pathKernel φ ε s T (meetingSwapPair p).2),
    Lp.coeFn_add (pathKernel φ ε s T p.1) (pathKernel φ ε s T p.2),
    (pathKernel_coe_provider φ ε s T (meetingSwapPair p).1).1,
    (pathKernel_coe_provider φ ε s T (meetingSwapPair p).2).1,
    (pathKernel_coe_provider φ ε s T p.1).1,
    (pathKernel_coe_provider φ ε s T p.2).1] with z ha hb h1 h2 h3 h4
  rw [ha, hb]
  simp only [Pi.add_apply]
  rw [h1, h2, h3, h4]
  by_cases hz : z ∈ Ioo s (s + T) ×ˢ (univ : Set ℝ)
  · have ht : s + T - z.1 ∈ Icc (0 : ℝ) (T : ℝ) := by
      constructor <;> linarith only [hz.1.1, hz.1.2]
    have hext (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
        X.IccExtend T.2 (s + T - z.1) = X ⟨s + T - z.1, ht⟩ :=
      IccExtend_of_mem T.2 X ht
    simp only [frozenPathFunction, indicator_of_mem hz]
    rw [hext, hext, hext, hext]
    exact meetingSwapPair_observable_sum p (fun y => φ.rescale ε (y - z.2))
      ⟨s + T - z.1, ht⟩
  · simp only [frozenPathFunction, indicator_of_notMem hz, add_zero]

/-- The transported suffix exchange is an involution; [BI-4.1]. -/
theorem meetingSwapPair_involutive (T : ℝ≥0) : Function.Involutive (meetingSwapPair (T := T)) := by
  intro p
  change pairOnReal (PathLaws.firstMeetingSwap T
    (pairOnNNReal (pairOnReal (PathLaws.firstMeetingSwap T (pairOnNNReal p))))) = p
  rw [pairOnNNReal_pairOnReal, PathLaws.firstMeetingSwap_involutive_provider,
    pairOnReal_pairOnNNReal]

/-- The literal post-meeting functional is measurable; [BI-4.1]. -/
theorem measurable_postMeetingJ (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) : Measurable (postMeetingJ φ ε (T := T)) := by
  have ht : Measurable (firstMeetingStop (T := T)) :=
    (measurable_pairHit T {0} isClosed_singleton).subtype_mk
  exact measurable_pathFunctionalJ_endpoints φ ε T _ _ ht measurable_const
    (fun p => (firstMeetingStop p).2)

/-- Measurability of the full-horizon path functional; [BI-4.1]. -/
theorem measurable_fullJ (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) :
    Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩) := by
  exact measurable_pathFunctionalJ_endpoints φ ε T _ _ measurable_const measurable_const
    (fun _ => T.2)

end KPZInvariance

end
