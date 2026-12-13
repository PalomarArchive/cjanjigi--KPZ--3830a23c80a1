module

public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Data.Finset.Sort

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin §§7.1, 9.1: agreement on ordered finite rectangles determines a path law. -/
theorem eq_of_ordered_cylinder_eq {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (P Q : ProbabilityMeasure (ProcessPath E))
    (h : ∀ (ts : List S), ts.IsChain (· < ·) → ∀ (A : ∀ t, Set (E t)),
      (∀ t, MeasurableSet (A t)) →
      (P : Measure (ProcessPath E)) (Set.ofPred (fun ω => ∀ t ∈ ts, ω t ∈ A t)) =
      (Q : Measure (ProcessPath E)) (Set.ofPred (fun ω => ∀ t ∈ ts, ω t ∈ A t))) :
    P = Q := by
  classical
  -- Sort the finite support of each rectangular cylinder, including the empty support.
  have hrect : ∀ B ∈ squareCylinders (fun t => {A : Set (E t) | MeasurableSet A}),
      (P : Measure (ProcessPath E)) B = (Q : Measure (ProcessPath E)) B := by
    rintro B ⟨s, A, hA, rfl⟩
    have hmeas : ∀ t, MeasurableSet (A t) := by simpa only [mem_univ_pi, mem_ofPred_eq] using hA
    have hordered := h (s.sort (· ≤ ·)) s.sortedLT_sort.isChain A hmeas
    simpa only [Finset.mem_sort, Set.pi, Finset.mem_coe] using hordered
  -- Rectangles form a generating π-system, so finite-measure uniqueness applies.
  apply Subtype.ext
  change (P : Measure (ProcessPath E)) = (Q : Measure (ProcessPath E))
  exact ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (fun _ => MeasurableSet.univ))
    hrect (by simp)

/-- Dynkin §§7.1, 9.1, (9.2): measurable ordered rectangle evaluations give a measurable path law. -/
theorem measurable_of_ordered_cylinder_eval {Z S : Type*} [MeasurableSpace Z]
    [LinearOrder S] {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    (F : Z → ProbabilityMeasure (ProcessPath E))
    (h : ∀ (ts : List S), ts.IsChain (· < ·) → ∀ (A : ∀ t, Set (E t)),
      (∀ t, MeasurableSet (A t)) →
      Measurable (fun z => (F z : Measure (ProcessPath E))
        (Set.ofPred (fun ω => ∀ t ∈ ts, ω t ∈ A t)))) : Measurable F := by
  classical
  -- Sorting translates every finite rectangle into one of the supplied evaluations.
  have hrect : ∀ B ∈ squareCylinders (fun t => {A : Set (E t) | MeasurableSet A}),
      Measurable (fun z => (F z : Measure (ProcessPath E)) B) := by
    rintro B ⟨s, A, hA, rfl⟩
    have hmeas : ∀ t, MeasurableSet (A t) := by simpa only [mem_univ_pi, mem_ofPred_eq] using hA
    have hordered := h (s.sort (· ≤ ·)) s.sortedLT_sort.isChain A hmeas
    simpa only [Finset.mem_sort, Set.pi, Finset.mem_coe] using hordered
  -- Extend evaluation measurability from the generating π-system to the product field.
  have hmeasure : Measurable (fun z => (F z : Measure (ProcessPath E))) :=
    Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (fun _ => MeasurableSet.univ)) hrect
  exact hmeasure.subtype_mk

end ExtremeDecomposition

end
