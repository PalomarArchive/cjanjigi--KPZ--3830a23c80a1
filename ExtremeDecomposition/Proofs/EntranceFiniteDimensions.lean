module

public import ExtremeDecomposition.Proofs.EntranceFiniteDimensionsAux
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

variable {S : Type*} [LinearOrder S] {E : S → Type*}
  [∀ s, MeasurableSpace (E s)]

omit [∀ s, MeasurableSpace (E s)] in
private theorem mem_tprod_iff {ts : List S} (ht : ts.Nodup)
    (A : ∀ s, Set (E s)) (v : List.TProd E ts) :
    v ∈ Set.tprod ts A ↔ ∀ s (hs : s ∈ ts), v.elim hs ∈ A s := by
  induction ts with
  | nil =>
    constructor
    · intro _ s hs
      exact False.elim (List.not_mem_nil hs)
    · intro _
      exact mem_univ _
  | cons t ts ih =>
    change v.1 ∈ A t ∧ v.2 ∈ Set.tprod ts A ↔ _
    rw [ih ht.of_cons]
    constructor
    · rintro ⟨hv, hvs⟩ s hs
      by_cases hst : s = t
      · subst s
        simpa only [List.TProd.elim_self] using hv
      · rw [List.TProd.elim_of_ne hs hst]
        exact hvs s ((List.mem_cons.mp hs).resolve_left hst)
    · intro hv
      refine ⟨?_, fun s hs => ?_⟩
      · simpa only [List.TProd.elim_self] using hv t List.mem_cons_self
      simpa only [List.TProd.elim_of_mem ht hs] using hv s (List.mem_cons_of_mem t hs)

/-- Dynkin (10.1), with exit law one, on the dependent finite-coordinate space:
sort the times, form their ordered product, and retain its coordinate values. -/
noncomputable def entranceFiniteMeasure (p : TransitionKernels E)
    (ν : (t : S) → ProbabilityMeasure (E t)) (J : Finset S) :
    Measure ((t : J) → E t.val) :=
  (entranceListMeasure p ν J.sort J.sortedLT_sort.isChain).map
    (fun v t => v.elim ((Finset.mem_sort (· ≤ ·)).2 t.property))

private theorem entranceFiniteMeasure_measurable (J : Finset S) :
    Measurable (fun (v : List.TProd E J.sort) (t : J) =>
      v.elim ((Finset.mem_sort (· ≤ ·)).2 t.property)) :=
  Measurable.of_eval (fun _ => measurable_tProd_elim _)

/-- Dynkin (10.1): the finite-coordinate entrance measure is a probability,
also when its set of times is empty. -/
theorem entranceFiniteMeasure_isProbability (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (ν : (t : S) → ProbabilityMeasure (E t))
    (J : Finset S) : IsProbabilityMeasure (entranceFiniteMeasure p ν J) := by
  have := entranceListMeasure_isProbability p hp ν J.sort J.sortedLT_sort.isChain
  unfold entranceFiniteMeasure
  infer_instance

/-- Dynkin (10.1): coordinate rectangles have the same mass before and after
passing from the ordered iterated product to the finite-coordinate space. -/
theorem entranceFiniteMeasure_rectangle (p : TransitionKernels E)
    (ν : (t : S) → ProbabilityMeasure (E t)) (J : Finset S)
    (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)) :
    entranceFiniteMeasure p ν J {x | ∀ s : J, x s ∈ A s.val} =
      entranceListMeasure p ν J.sort J.sortedLT_sort.isChain (Set.tprod J.sort A) := by
  have hrect : MeasurableSet {x : (s : J) → E s.val | ∀ s : J, x s ∈ A s.val} :=
    MeasurableSet.univ_pi' (fun s : J => hA s.val)
  rw [entranceFiniteMeasure, Measure.map_apply (entranceFiniteMeasure_measurable J) hrect]
  congr 1
  ext v
  rw [mem_tprod_iff (J.sort_nodup (· ≤ ·))]
  constructor
  · intro hv s hs
    exact hv ⟨s, (Finset.mem_sort (· ≤ ·)).1 hs⟩
  · intro hv s
    exact hv s.val ((Finset.mem_sort (· ≤ ·)).2 s.property)

private theorem entranceListMeasure_congr (p : TransitionKernels E)
    (ν : (t : S) → ProbabilityMeasure (E t))
    (A : ∀ s, Set (E s)) {us ts : List S} (heq : us = ts)
    (hu : us.IsChain (· < ·)) (ht : ts.IsChain (· < ·)) :
    entranceListMeasure p ν us hu (Set.tprod us A) =
      entranceListMeasure p ν ts ht (Set.tprod ts A) := by
  subst ts
  rfl

/-- Dynkin (9.2) and (10.1), with exit law one: finite entrance measures commute
with every finite-coordinate restriction. -/
theorem entranceFiniteMeasure_projective (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (ν : (t : S) → ProbabilityMeasure (E t))
    (hν : ∀ s t (hst : s < t),
      (ν s : Measure (E s)).bind (p s t hst) = (ν t : Measure (E t))) :
    IsProjectiveMeasureFamily (entranceFiniteMeasure p ν) := by
  classical
  intro I J hJI
  have hrestrict : Measurable (Finset.restrict₂ (π := E) hJI) :=
    Finset.measurable_restrict₂ hJI
  have := entranceFiniteMeasure_isProbability p hp ν I
  have := entranceFiniteMeasure_isProbability p hp ν J
  have : IsProbabilityMeasure ((entranceFiniteMeasure p ν I).map (Finset.restrict₂ hJI)) :=
    inferInstance
  -- Measurable rectangles generate the finite product field and form a π-system.
  apply ext_of_generate_finite
    (Set.pi univ '' Set.pi univ (fun s : J => {A : Set (E s.val) | MeasurableSet A}))
    generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨A, hA, rfl⟩
    have hAm (s : J) : MeasurableSet (A s) := hA s (mem_univ s)
    let B (s : S) : Set (E s) := if hs : s ∈ J then A ⟨s, hs⟩ else univ
    have hB (s : S) : MeasurableSet (B s) := by
      dsimp only [B]
      split
      · exact hAm _
      · exact MeasurableSet.univ
    have hJ : {x : (s : J) → E s.val | ∀ s : J, x s ∈ B s.val} = Set.pi univ A := by
      ext x
      simp only [mem_ofPred_eq, mem_univ_pi, B, dite_eq_left (Subtype.property _)]
    have hI : Finset.restrict₂ hJI ⁻¹' Set.pi univ A =
        {x : (s : I) → E s.val | ∀ s : I, x s ∈ B s.val} := by
      rw [Finset.restrict₂_preimage]
      ext x
      simp only [mem_univ_pi, mem_ofPred_eq, B]
    -- A subset of a sorted finite set is an ordered sublist of it.
    have hsub : J.sort.Sublist I.sort :=
      List.sublist_of_subperm_of_pairwise
        ((J.sort_nodup (· ≤ ·)).subperm (fun _ hs =>
          (Finset.mem_sort (· ≤ ·)).2 (hJI ((Finset.mem_sort (· ≤ ·)).1 hs))))
        (J.pairwise_sort (· ≤ ·)) (I.pairwise_sort (· ≤ ·))
    have hfull : ∀ t ∈ I.sort, t ∉ J.sort → B t = univ := by
      intro t _ ht
      exact dite_eq_right (fun h => ht ((Finset.mem_sort (· ≤ ·)).2 h))
    have hrect : MeasurableSet (Set.pi univ A) :=
      MeasurableSet.univ_pi hAm
    rw [Measure.map_apply hrestrict hrect, hI, ← hJ,
      entranceFiniteMeasure_rectangle p ν J B hB,
      entranceFiniteMeasure_rectangle p ν I B hB]
    exact (entranceListMeasure_sublist p hp ν hν B hB hsub
      I.sortedLT_sort.isChain J.sortedLT_sort.isChain hfull).symm
  · exact measure_univ.trans measure_univ.symm

/-- Dynkin (10.1), with exit law one: the finite-coordinate measure has the
prescribed integral on every strictly ordered measurable rectangle. -/
theorem entranceFiniteMeasure_ordered_rectangle (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (ν : (t : S) → ProbabilityMeasure (E t))
    (t : S) (ts : List S) (ht : (t :: ts).IsChain (· < ·))
    (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)) :
    entranceFiniteMeasure p ν (t :: ts).toFinset
      {x | ∀ s : (t :: ts).toFinset, x s ∈ A s.val} =
      ∫⁻ x, cylinderKernel p A hA t ts ht x univ ∂((ν t : Measure (E t)).restrict (A t)) := by
  have hpair : (t :: ts).Pairwise (· < ·) := List.isChain_iff_pairwise.mp ht
  have hsort : (t :: ts).toFinset.sort = t :: ts :=
    (List.toFinset_sort (· ≤ ·) hpair.nodup).2 (hpair.imp (fun h => le_of_lt h))
  -- Sorting recovers precisely the order already given in the cylinder formula.
  calc
    _ = entranceListMeasure p ν (t :: ts).toFinset.sort
        (t :: ts).toFinset.sortedLT_sort.isChain (Set.tprod (t :: ts).toFinset.sort A) :=
      entranceFiniteMeasure_rectangle p ν _ A hA
    _ = entranceListMeasure p ν (t :: ts) ht (Set.tprod (t :: ts) A) :=
      entranceListMeasure_congr p ν A hsort _ ht
    _ = _ := entranceListMeasure_tprod p hp ν A hA t ts ht

/-- Dynkin (9.2) and (10.1), with exit law one: a coherent entrance law gives
a projective family of probability measures with its ordered cylinder formula. -/
theorem exists_entrance_projectiveFamily {S : Type*} [LinearOrder S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (ν : (t : S) → ProbabilityMeasure (E t))
    (hν : ∀ s t (hst : s < t),
      (ν s : Measure (E s)).bind (p s t hst) = (ν t : Measure (E t))) :
    ∃ F : (J : Finset S) → Measure ((t : J) → E t.val),
      (∀ J, IsProbabilityMeasure (F J)) ∧ IsProjectiveMeasureFamily F ∧
      ∀ (t : S) (ts : List S) (ht : (t :: ts).IsChain (· < ·))
        (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)),
        Measurable (fun x => cylinderKernel p A hA t ts ht x Set.univ) ∧
        F (t :: ts).toFinset {x | ∀ s : (t :: ts).toFinset, x s ∈ A s.val} =
          ∫⁻ x, cylinderKernel p A hA t ts ht x Set.univ
            ∂((ν t : Measure (E t)).restrict (A t)) := by
  -- Form the chronological products, then apply the coordinate-deletion identities.
  refine ⟨entranceFiniteMeasure p ν, entranceFiniteMeasure_isProbability p hp ν,
    entranceFiniteMeasure_projective p hp ν hν, ?_⟩
  intro t ts ht A hA
  exact ⟨(cylinderKernel p A hA t ts ht).measurable_coe MeasurableSet.univ,
    entranceFiniteMeasure_ordered_rectangle p hp ν t ts ht A hA⟩

end ExtremeDecomposition

end
