module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsExtremeZeroOneField

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

/-- The events having probability zero or one under every extreme law form a unique
σ-algebra, as in Dynkin (3.14). -/
theorem existsUnique_extremeZeroOneField_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) :
    ∃! m₁ : MeasurableSpace Ω, @IsExtremeZeroOneField Ω m M m₁ := by
  classical
  -- Complements exchange the two possible probabilities in (3.14).
  have hcompl (A : Set Ω) (hA : IsExtremeZeroOneEvent M A) :
      IsExtremeZeroOneEvent M Aᶜ := by
    refine ⟨hA.1.compl, ?_⟩
    intro P hP
    rw [prob_compl_eq_one_sub hA.1]
    rcases hA.2 P hP with hzero | hone
    · exact Or.inr (by rw [hzero, tsub_zero])
    · exact Or.inl (by rw [hone, tsub_self])
  -- A countable union is null if all terms are null, and full otherwise.
  have hunion (A : ℕ → Set Ω) (hA : ∀ n, IsExtremeZeroOneEvent M (A n)) :
      IsExtremeZeroOneEvent M (⋃ n, A n) := by
    refine ⟨MeasurableSet.iUnion (fun n => (hA n).1), ?_⟩
    intro P hP
    by_cases hnull : ∀ n, (P : Measure Ω) (A n) = 0
    · exact Or.inl (measure_iUnion_null hnull)
    · obtain ⟨n, hn⟩ := not_forall.mp hnull
      have hfull : (P : Measure Ω) (A n) = 1 := ((hA n).2 P hP).resolve_left hn
      exact Or.inr (le_antisymm prob_le_one (hfull ▸ measure_mono (subset_iUnion A n)))
  -- Use these closure properties as the measurable-space axioms.
  let m₁ : MeasurableSpace Ω :=
    { MeasurableSet' := IsExtremeZeroOneEvent M
      measurableSet_empty := ⟨MeasurableSet.empty, fun P _ => Or.inl (measure_empty)⟩
      measurableSet_compl := hcompl
      measurableSet_iUnion := hunion }
  refine ⟨m₁, (fun _ => Iff.rfl), ?_⟩
  -- The event characterization determines the field by extensionality.
  intro m₂ h₂
  exact MeasurableSpace.ext (fun A => h₂ A)

end ExtremeDecomposition

end
