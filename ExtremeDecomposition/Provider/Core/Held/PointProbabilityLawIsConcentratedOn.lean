module

public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn
public import ExtremeDecomposition.Frozen.Core.Barycentre.PointProbability
public import ExtremeDecomposition.Frozen.Core.Held.IsExtremePointAllProbabilitiesIffMemZeroOneLaws
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.PiSystem

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- The point-probability representing law is concentrated on extreme probabilities
on a countably generated space (Dynkin §2.3(iii), corrected by DY-A3). -/
theorem pointProbability_law_isConcentratedOn_provider {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (P : ProbabilityMeasure Ω) :
    IsConcentratedOn
      (P.map (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
        (Set.univ : Set (ProbabilityMeasure Ω)))))
      {R | R.val ∈ extremePoints Set.univ} := by
  classical
  let G := MeasurableSpace.countableGeneratingSet Ω
  let : Countable G := MeasurableSpace.countable_countableGeneratingSet.to_subtype
  let F : Finset G → Set Ω := fun s => ⋂ a ∈ s, (a : Set Ω)
  let C : Set (Set Ω) := Set.range F
  -- Close the countable generator under finite intersections.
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
  have hgen : m = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := Ω)]
      exact MeasurableSpace.generateFrom_mono hsub
    · exact MeasurableSpace.generateFrom_le hmeas
  let S : Set (ProbabilityMeasure Ω) :=
    {R | ∀ A ∈ C, (R : Measure Ω) A = 0 ∨ (R : Measure Ω) A = 1}
  -- Countably many measurable evaluation tests define a measurable set of laws.
  have hS : MeasurableSet S := by
    change MeasurableSet {R : ProbabilityMeasure Ω | ∀ A ∈ C, (R : Measure Ω) A = 0 ∨ (R : Measure Ω) A = 1}
    simp only [ofPred_forall]
    apply MeasurableSet.biInter hcount
    intro A hA
    exact (measurableSet_eq_fun ((Measure.measurable_coe (hmeas A hA)).comp measurable_subtype_coe) measurable_const).union
      (measurableSet_eq_fun ((Measure.measurable_coe (hmeas A hA)).comp measurable_subtype_coe) measurable_const)
  -- The zero-or-one property is a Dynkin system, so it extends to every event.
  have hSE : ∀ R ∈ S, R ∈ extremePoints Set.univ := by
    intro R hR
    apply (isExtremePoint_all_probabilities_iff_mem_zeroOneLaws R).2
    refine ⟨le_rfl, ?_⟩
    apply MeasurableSpace.induction_on_inter hgen hpi
      (C := fun A _ => (R : Measure Ω) A = 0 ∨ (R : Measure Ω) A = 1)
    · exact Or.inl (measure_empty)
    · exact fun A hA => hR A hA
    · intro A hA hzeroone
      rw [measure_compl hA (measure_ne_top _ _), measure_univ]
      rcases hzeroone with hzero | hone
      · exact Or.inr (by rw [hzero, tsub_zero])
      · exact Or.inl (by rw [hone, tsub_self])
    · intro f _ _ hf
      by_cases hex : ∃ n, (R : Measure Ω) (f n) = 1
      · obtain ⟨n, hn⟩ := hex
        exact Or.inr (le_antisymm prob_le_one (hn ▸ measure_mono (subset_iUnion f n)))
      · exact Or.inl (measure_iUnion_null fun n => (hf n).resolve_right fun hn => hex ⟨n, hn⟩)
  -- Every point probability passes the tests; transfer this through (2.3).
  have hmap : Measurable (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
      (Set.univ : Set (ProbabilityMeasure Ω)))) :=
    Measure.measurable_dirac.subtype_mk.subtype_mk
  have hfull : ∀ᵐ R ∂((P.map (fun ω : Ω => (⟨pointProbability ω, Set.mem_univ _⟩ :
      (Set.univ : Set (ProbabilityMeasure Ω))))) : Measure (Set.univ : Set (ProbabilityMeasure Ω))), R.val ∈ S := by
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hmap.aemeasurable (hS.preimage measurable_subtype_coe)).2
    exact Filter.Eventually.of_forall fun ω A hA =>
      Measure.dirac_apply_eq_zero_or_one
  exact hfull.mono fun R hR => hSE R.val hR

end ExtremeDecomposition

end
