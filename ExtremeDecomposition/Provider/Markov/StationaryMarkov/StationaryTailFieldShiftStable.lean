module

public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IntegerShift
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryTailField
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryInvariantTailField

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace ExtremeDecomposition

/-- Dynkin §12.1: the past tail is stable under the unit shift, and its unit-shift
invariant events are exactly its events invariant under all integer shifts. -/
theorem stationaryTailField_shift_stable_provider {E : Type*} [MeasurableSpace E] :
    @Measurable (ℤ → E) (ℤ → E) (stationaryTailField E) (stationaryTailField E)
      (integerShift 1) ∧
    ∀ A : Set (ℤ → E), MeasurableSet[stationaryInvariantTailField E] A ↔
      MeasurableSet[stationaryTailField E] A ∧ ∀ k : ℤ, integerShift k ⁻¹' A = A := by
  -- Reindex each past coordinate by one; the source cutoff becomes s + 1.
  have hpast (s : ℤ) :
      @Measurable (ℤ → E) (ℤ → E) (pastLE (fun _ : ℤ => E) (s + 1))
        (pastLE (fun _ : ℤ => E) s) (integerShift 1) := by
    rw [measurable_iff_comap_le]
    unfold pastLE coordinateField
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    rw [MeasurableSpace.comap_comp]
    have ht : t.val + 1 ≤ s + 1 := by
      have ht := t.property
      change t.val ≤ s at ht
      omega
    exact le_iSup_of_le (⟨t.val + 1, ht⟩ : Set.Iic (s + 1)) le_rfl
  have htail :
      @Measurable (ℤ → E) (ℤ → E) (stationaryTailField E) (stationaryTailField E)
        (integerShift 1) := by
    intro A hA
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro s
    have h := hpast (s - 1) (MeasurableSpace.measurableSet_iInf.mp hA (s - 1))
    have hs : s - 1 + 1 = s := by omega
    rw [hs] at h
    exact h
  -- Composition adds shift parameters, including the inverse parameter -1.
  have hcomp (k l : ℤ) (A : Set (ℤ → E)) :
      integerShift k ⁻¹' (integerShift l ⁻¹' A) = integerShift (k + l) ⁻¹' A := by
    have hfun : (integerShift l ∘ integerShift k : (ℤ → E) → (ℤ → E)) =
        integerShift (k + l) := by
      funext ω s
      simp only [Function.comp_apply, integerShift]
      congr 1
      omega
    rw [← Set.preimage_comp, hfun]
  have hzero : (integerShift (0 : ℤ) : (ℤ → E) → (ℤ → E)) = id := by
    funext ω s
    change ω (s + 0) = ω s
    congr 1
    omega
  refine ⟨htail, ?_⟩
  intro A
  change (MeasurableSet[stationaryTailField E] A ∧ integerShift 1 ⁻¹' A = A) ↔ _
  constructor
  · rintro ⟨hA, hunit⟩
    -- Pull the unit invariance back by its inverse.
    have hinverse : integerShift (-1) ⁻¹' A = A := by
      have h := congrArg (fun B => integerShift (-1) ⁻¹' B) hunit
      rw [hcomp] at h
      have hz : (-1 : ℤ) + 1 = 0 := by omega
      rw [hz, hzero, Set.preimage_id_eq] at h
      exact h.symm
    refine ⟨hA, ?_⟩
    intro k
    -- Iterate forward and backward from zero to cover every integer.
    induction k using Int.induction_on with
    | zero => exact hzero ▸ rfl
    | succ n ih =>
        rw [← hcomp, hunit, ih]
    | pred n ih =>
        rw [sub_eq_add_neg, ← hcomp, hinverse, ih]
  · rintro ⟨hA, hall⟩
    exact ⟨hA, hall 1⟩

end ExtremeDecomposition

end
