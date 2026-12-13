module

public import PathLaws.BrownianBridgeGibbs.FirstHit

/-! Exterior measurability of the corrected first-hit event on an upper dyadic branch. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace PathLaws.BrownianBridgeGibbs

/-- On each upper dyadic branch, the actual parabolically corrected hit,
a Borel guard on its time, and Borel endpoint guards are determined by
the two exterior restrictions. The actual-hit flag retains hits at the
cap and excludes censored non-hits. Source: CGH, `p.locreg`, corrected
first-hit argument; KM-OUTLINE-INT, §2, Rise. -/
theorem exists_measurableSet_parabolic_firstHit_dyadic_exterior
    (A : ℝ≥0) (b : ℝ) (_hb : (A : ℝ) < b) (r : ℝ) (n : ℕ) (c : Set.Iic A)
    (D : Set ℝ≥0) (G : Set (ℝ × ℝ)) (hD : MeasurableSet D) (hG : MeasurableSet G) :
    let X : C(ℝ, ℝ) → C(ℝ≥0, ℝ) :=
      fun h => ⟨fun u => h (u : ℝ) + (u : ℝ)^2 / 2 - h 0, by fun_prop⟩
    let χ := fun h => firstBarrierHit A 0 r (X h)
    let O := fun h : C(ℝ, ℝ) =>
      (h.restrict (Set.Iic (c.1 : ℝ)), h.restrict (Set.Ici b))
    let E := {h : C(ℝ, ℝ) |
      (∃ u : ℝ≥0, u ≤ A ∧ X h u = r) ∧
      χ h ∈ D ∧ cappedDyadicCeil A n (χ h) = c.1 ∧ (h 0, h b) ∈ G}
    ∃ S : Set (C(Set.Iic (c.1 : ℝ), ℝ) × C(Set.Ici b, ℝ)),
      MeasurableSet S ∧ O ⁻¹' S = E := by
  intro X χ O E
  let τ : C(ℝ≥0, ℝ) → ℝ≥0 := firstBarrierHit A 0 r
  let τn : C(ℝ≥0, ℝ) → ℝ≥0 := fun w => cappedDyadicCeil A n (τ w)
  let hτ := isStoppingTime_firstBarrierHit A 0 r
  let hτn := (firstBarrierHit_dyadic A 0 r).1 n
  let B : Set C(ℝ≥0, ℝ) := {w | (∃ u ≤ A, w u = r) ∧ τ w ∈ D}
  -- The actual-hit flag and the hit-time guard are both known at the hit.
  have hhit : MeasurableSet[hτ.measurableSpace] {w | ∃ u ≤ A, w u = r} := by
    simpa only [ContinuousMap.zero_apply, zero_add] using
      measurableSet_barrier_hit_at_firstBarrierHit A 0 r
  have htime : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have hB : MeasurableSet[hτ.measurableSpace] B := hhit.inter (htime hD)
  have hBn : MeasurableSet[hτn.measurableSpace] B :=
    firstBarrierHit_measurableSpace_le_dyadic A 0 r n B hB
  -- Finite-valued stopping-time fibers turn this into a deterministic past event.
  have hcount : (Set.range (fun w => (τn w : WithTop ℝ≥0))).Countable := by
    change (Set.range ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ∘ τn)).Countable
    rw [Set.range_comp]
    exact ((firstBarrierHit_dyadic A 0 r).2.1 n).countable.image _
  have hfiber := hτn.measurableSet_eq_of_countable_range' hcount c.1
  have hpast : MeasurableSet[brownianNaturalFiltration c.1]
      (B ∩ {w | τn w = c.1}) := by
    have hi := (hτn.measurableSet_inter_eq_iff B c.1).mp (hBn.inter hfiber)
    simpa only [WithTop.coe_inj] using hi
  -- Every corrected evaluation through c uses only left exterior evaluations.
  let m := MeasurableSpace.comap O inferInstance
  have hO : Measurable[m] O := comap_measurable O
  have hleft (u : ℝ) (hu : u ≤ (c.1 : ℝ)) :
      Measurable[m] (fun h : C(ℝ, ℝ) => h u) :=
    (ContinuousMap.measurable_eval (⟨u, hu⟩ : Set.Iic (c.1 : ℝ))).comp hO.fst
  have hzero : Measurable[m] (fun h : C(ℝ, ℝ) => h 0) :=
    hleft 0 c.1.coe_nonneg
  have hX : Measurable[m, brownianNaturalFiltration c.1] X := by
    rw [brownianNaturalFiltration, Filtration.natural_eq_comap,
      measurable_comap_iff]
    apply Measurable.of_eval
    intro u
    exact ((hleft u.1 (show (u.1 : ℝ) ≤ (c.1 : ℝ) from u.2)).add
      measurable_const).sub hzero
  have hbranch : MeasurableSet[m] (X ⁻¹' (B ∩ {w | τn w = c.1})) := hX hpast
  -- Both endpoint observations also factor through the exterior pair.
  have hright : Measurable[m] (fun h : C(ℝ, ℝ) => h b) :=
    (ContinuousMap.measurable_eval (⟨b, le_rfl⟩ : Set.Ici b)).comp hO.snd
  have hguard : MeasurableSet[m] {h : C(ℝ, ℝ) | (h 0, h b) ∈ G} :=
    (hzero.prodMk hright) hG
  have hE : MeasurableSet[m] E := by
    convert hbranch.inter hguard using 1
    ext h
    change ((∃ u : ℝ≥0, u ≤ A ∧ X h u = r) ∧
        firstBarrierHit A 0 r (X h) ∈ D ∧
        cappedDyadicCeil A n (firstBarrierHit A 0 r (X h)) = c.1 ∧ (h 0, h b) ∈ G) ↔
      ((((∃ u : ℝ≥0, u ≤ A ∧ X h u = r) ∧ firstBarrierHit A 0 r (X h) ∈ D) ∧
        cappedDyadicCeil A n (firstBarrierHit A 0 r (X h)) = c.1) ∧ (h 0, h b) ∈ G)
    simp only [and_assoc]
  -- A set in the exterior comap is literally the preimage of a Borel set.
  exact MeasurableSpace.measurableSet_comap.mp hE

end PathLaws.BrownianBridgeGibbs
