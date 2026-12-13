module

public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsUniqueFutureLawAux
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsFutureLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin §9.1, (9.2): the strict-future laws form a measurable family in the
starting state, for an arbitrary linearly ordered time set. -/
theorem exists_measurable_futureLaw {S : Type*} [LinearOrder S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p) (s : S) :
    ∃ F : E s → ProbabilityMeasure (FuturePath E s),
      Measurable F ∧ ∀ x, IsFutureLaw p s x (F x) := by
  classical
  -- Choose the extensions of the coherent entrance marginals in (9.2).
  choose F hF using exists_futureEntrance_extension p hp s
  have hfuture : ∀ x, IsFutureLaw p s x (F x) := by
    intro x ts ht A hA
    have htimes : ∀ t ∈ ts, s < t :=
      (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp ht)).1
    let us : List (Ioi s) := ts.attachWith (fun t => s < t) htimes
    have hmap : us.map Subtype.val = ts := List.attachWith_map_subtype_val htimes
    have hu : us.IsChain (· < ·) :=
      (List.isChain_map Subtype.val).1 (hmap ▸ ht.tail)
    have hsu : (s :: us.map Subtype.val).IsChain (· < ·) := hmap ▸ ht
    have heval := futureEntrance_extension_rectangle p hp s x (F x) (hF x)
      us hu A hA hsu
    have hevent : {y : FuturePath E s | ∀ t : Ioi s,
        t.val ∈ us.map Subtype.val → y t ∈ A t.val} =
        {y | ∀ t ∈ us, y t ∈ A t.val} := by
      simp only [List.mem_map_of_injective Subtype.val_injective]
    rw [← hevent] at heval
    simpa only [hmap] using heval
  -- Every ordered rectangle evaluation is the measurable chronological kernel.
  have hmeas : Measurable F := by
    apply measurable_of_ordered_cylinder_eval F
    intro ts ht B hB
    let A (t : S) : Set (E t) := if h : s < t then B ⟨t, h⟩ else univ
    have hA (t : S) : MeasurableSet (A t) := by
      dsimp only [A]
      split
      · exact hB _
      · exact MeasurableSet.univ
    have hts : (s :: ts.map Subtype.val).IsChain (· < ·) := by
      apply ((List.isChain_map Subtype.val).2 ht).cons
      intro t ht
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? ht)
      exact u.property
    have hAt (t : Ioi s) : A t.val = B t := dite_eq_left t.property
    have heval (x : E s) :
        (F x : Measure (FuturePath E s)) {y | ∀ t ∈ ts, y t ∈ B t} =
          cylinderKernel p A hA s (ts.map Subtype.val) hts x univ := by
      have h := hfuture x (ts.map Subtype.val) hts A hA
      simpa only [List.mem_map_of_injective Subtype.val_injective, hAt] using h
    simp_rw [heval]
    exact (cylinderKernel p A hA s (ts.map Subtype.val) hts).measurable_coe
      MeasurableSet.univ
  exact ⟨F, hmeas, hfuture⟩

end ExtremeDecomposition

end
