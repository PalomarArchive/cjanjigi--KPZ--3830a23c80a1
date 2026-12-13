module

public import PathLaws.Polymer.OCY.TodaContinuousPast
public import PathLaws.Polymer.OCY.TodaEntranceCompactWeakLimitAux

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace PathLaws.Polymer.OCY

/-- The cylinders of O'Connell Proposition 8.1 are measurable, by
`generateFrom_pastCylinders`. -/
theorem measurableSet_of_mem_pastCylinders (N : ℕ) (s : PositiveTime)
    {A : Set (PastPaths N s)} (hA : A ∈ pastCylinders N s) : MeasurableSet A := by
  -- A generating set is measurable in the generated sigma-algebra.
  have h := MeasurableSpace.measurableSet_generateFrom hA
  rwa [generateFrom_pastCylinders N s] at h

/-- The compact restriction evaluates to the same state as `ensemblePoint`,
as used in O'Connell Section 8. -/
theorem ocyCompactPath_eval (N : ℕ) (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (η : EnsemblePaths N) (t : Icc δ (T : ℝ)) :
    ocyCompactPath N T δ hδ η t =
      ensemblePoint N η ⟨t.1, lt_of_lt_of_le hδ t.2.1⟩ := by
  -- Both sides evaluate each ensemble curve at the same positive time.
  rfl

/-- A finite past cylinder is the pullback of a measurable compact-window
event, as in O'Connell Proposition 8.1 and Section 8. -/
theorem pastCylinder_compact (N : ℕ) (s : PositiveTime)
    (A : Set (PastPaths N s)) (hA : A ∈ pastCylinders N s) :
    MeasurableSet A ∧ ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ (s.1 : ℝ) ∧
      ∃ B : Set C(Icc δ (s.1 : ℝ), Fin (N + 1) → ℝ), MeasurableSet B ∧
        ∀ η : EnsemblePaths N,
          pastRestriction N s η ∈ A ↔
            ocyCompactPath N ⟨s.1, le_of_lt s.2⟩ δ hδ η ∈ B := by
  classical
  refine ⟨measurableSet_of_mem_pastCylinders N s hA, ?_⟩
  -- Unpack the literal finite-intersection cylinder witness.
  obtain ⟨F, _, E, hE, hAeq⟩ := hA
  -- The endpoint and finitely many positive observation times have a positive lower bound.
  have hbound : ∀ F : Finset {u : PositiveTime // u ≤ s},
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ (s.1 : ℝ) ∧ ∀ u ∈ F, δ ≤ (u.1.1 : ℝ) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨s.1, s.2, le_rfl, by simp⟩
    | @insert u F hu ih =>
      obtain ⟨δ, hδ, hs, hF⟩ := ih
      refine ⟨min δ u.1.1, lt_min hδ u.1.2, (min_le_left _ _).trans hs, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hF v hv)
  obtain ⟨δ, hδ, hs, hF⟩ := hbound F
  -- Choose the measurable state set underlying each observed factor.
  have hex : ∀ u ∈ F, ∃ D : Set (TodaState N), MeasurableSet D ∧
      (fun p : PastPaths N s => fun i => p i u) ⁻¹' D = E u := by
    intro u hu
    exact MeasurableSpace.measurableSet_comap.mp (hE u hu)
  choose D hD hDE using hex
  let t (u : {u : PositiveTime // u ≤ s}) (hu : u ∈ F) : Icc δ (s.1 : ℝ) :=
    ⟨u.1.1, hF u hu, u.2⟩
  let B : Set C(Icc δ (s.1 : ℝ), Fin (N + 1) → ℝ) :=
    ⋂ u : ↥F, (fun p => p (t u.1 u.2)) ⁻¹' D u.1 u.2
  refine ⟨δ, hδ, hs, B, ?_, ?_⟩
  · -- Finite intersections of measurable compact evaluations are measurable.
    apply MeasurableSet.iInter
    intro u
    exact (hD u.1 u.2).preimage (ContinuousMap.measurable_eval (t u.1 u.2))
  · -- The two restrictions agree at each observation time.
    intro η
    rw [hAeq]
    change (pastRestriction N s η ∈ ⋂ u ∈ F, E u) ↔
      ocyCompactPath N ⟨s.1, le_of_lt s.2⟩ δ hδ η ∈
        ⋂ u : ↥F, (fun p => p (t u.1 u.2)) ⁻¹' D u.1 u.2
    simp only [mem_iInter, mem_preimage]
    constructor
    · intro h u
      have hmem := h u.1 u.2
      rw [← hDE u.1 u.2] at hmem
      exact hmem
    · intro h u hu
      rw [← hDE u hu]
      exact h ⟨u, hu⟩

end PathLaws.Polymer.OCY

end
