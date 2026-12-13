module

public import KPZHorizon.Frozen.HorizonJumps.HorizonJumpSet
public import KPZHorizon.Provider.NoncontinuousDrift.HorizonDriftContinuityProbabilityLtOne

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

/-- H `thm:SHEjumps`, KH-E5: on the pinned full event, a nonempty
unit-edge jump set is equivalent to failure of drift continuity at one. -/
theorem horizon_unit_edge_jumps_nonempty_event_eq :
    horizon_full_event ∩ {F | (horizonJumpSet F).Nonempty} =
      horizon_full_event ∩ (horizonDriftContinuityEvent 1)ᶜ := by
  ext F
  constructor
  · rintro ⟨hF, lam, hlam⟩
    refine ⟨hF, ?_⟩
    intro hc
    have he : (horizonEdgePath F 0 1).1 =
        (fun l => horizonDriftProcess 1 l F) := by
      funext l
      change F.1 l 1 - F.1 l 0 = F.1 l 1
      rw [hF.1 l, sub_zero]
    exact hlam (he ▸ hc.continuousAt)
  · rintro ⟨hF, hc⟩
    refine ⟨hF, ?_⟩
    have he : (horizonEdgePath F 0 1).1 =
        (fun l => horizonDriftProcess 1 l F) := by
      funext l
      change F.1 l 1 - F.1 l 0 = F.1 l 1
      rw [hF.1 l, sub_zero]
    change ∃ l, ¬ ContinuousAt (horizonEdgePath F 0 1).1 l
    rw [he]
    exact not_forall.mp (fun h => hc (continuous_iff_continuousAt.mpr h))

/-- H `thm:SHEjumps`, KH-E5: nonemptiness of the unit-edge jump set
on the common full event is measurable. -/
theorem measurableSet_horizon_unit_edge_jumps_nonempty :
    MeasurableSet (horizon_full_event ∩ {F | (horizonJumpSet F).Nonempty}) := by
  rw [horizon_unit_edge_jumps_nonempty_event_eq]
  exact measurableSet_horizon_full_event.inter
    (NoncontinuousDrift.measurableSet_continuityEvent 1).compl

/-- H `thm:SHEjumps`, KH-E5: the canonical unit edge has jumps with
positive probability, without an ergodicity hypothesis. -/
theorem horizon_unit_edge_jumps_nonempty_probability_pos
    (β : PositiveTemperature) (P : Measure HorizonPath)
    (hP : is_kpz_horizon_law β P) :
    0 < P (horizon_full_event ∩ {F | (horizonJumpSet F).Nonempty}) := by
  let : IsProbabilityMeasure P := hP.1
  -- The characterization supplies the common pinned event with full measure.
  have hchar := kpz_horizon_law_characterization_provider β P hP
  have hf : ∀ᵐ F ∂P, F ∈ horizon_full_event := (mem_ae_iff_prob_eq_one hchar.2.2.1).mpr hchar.2.2.2.1
  have he : P (horizon_full_event ∩ {F | (horizonJumpSet F).Nonempty}) =
      1 - P (horizonDriftContinuityEvent 1) := by
    rw [horizon_unit_edge_jumps_nonempty_event_eq]
    rw [P.measure_inter_eq_of_ae (t := horizon_full_event) hf]
    exact prob_compl_eq_one_sub (NoncontinuousDrift.measurableSet_continuityEvent 1)
  -- The accepted noncontinuity result excludes probability one for continuity.
  rw [he]
  exact tsub_pos_iff_lt.mpr
    (horizon_drift_continuity_probability_lt_one_provider 1 one_ne_zero β P hP)

end KPZHorizon

end
