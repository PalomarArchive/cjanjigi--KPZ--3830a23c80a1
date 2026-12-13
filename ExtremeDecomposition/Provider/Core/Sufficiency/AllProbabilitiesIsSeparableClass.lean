module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- On a countably generated space, a countable family of measurable events separates
all probability measures, as asserted in Dynkin §3.1. -/
theorem all_probabilities_isSeparableClass_provider {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] :
    IsSeparableClass (Set.univ : Set (@ProbabilityMeasure Ω m)) := by
  classical
  let G := MeasurableSpace.countableGeneratingSet Ω
  have hG : G.Countable := MeasurableSpace.countable_countableGeneratingSet
  let : Countable G := hG.to_subtype
  let F : Finset G → Set Ω := fun s => ⋂ a ∈ s, (a : Set Ω)
  let C : Set (Set Ω) := Set.range F
  -- Close the countable generator under finite intersections, including the empty one.
  have hcount : C.Countable := Set.countable_range F
  have hmeas : ∀ A ∈ C, MeasurableSet A := by
    rintro A ⟨s, rfl⟩
    exact Finset.measurableSet_biInter s (fun a _ =>
      MeasurableSpace.measurableSet_countableGeneratingSet a.property)
  have hsub : G ⊆ C := by
    intro A hA
    refine ⟨{⟨A, hA⟩}, ?_⟩
    simp only [F, Finset.mem_singleton, Set.iInter_iInter_eq_left]
  have hpi : IsPiSystem C := by
    rintro A ⟨s, rfl⟩ B ⟨t, rfl⟩ _
    refine ⟨s ∪ t, ?_⟩
    simp only [F, Finset.mem_union, Set.iInter_or, Set.iInter_inter_distrib]
  -- The enlarged family generates the same sigma algebra.
  have hgen : m = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := Ω)]
      exact MeasurableSpace.generateFrom_mono hsub
    · exact MeasurableSpace.generateFrom_le hmeas
  refine ⟨C, hcount, hmeas, ?_⟩
  -- Agreement on the generating pi-system determines finite measures.
  intro P _ R _ hagree
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_generate_finite C hgen hpi hagree (by simp only [measure_univ])

end ExtremeDecomposition

end
