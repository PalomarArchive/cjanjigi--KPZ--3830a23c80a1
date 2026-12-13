module

public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsUniqueFutureLawAux
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsFutureLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

private theorem future_chain {S : Type*} [LinearOrder S] (s : S)
    (ts : List (Ioi s)) (ht : ts.IsChain (· < ·)) :
    (s :: ts.map Subtype.val).IsChain (· < ·) := by
  apply ((List.isChain_map Subtype.val).2 ht).cons
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? ht)
  exact u.property

private theorem future_rectangle {S : Type*} [LinearOrder S]
    {E : S → Type*} [∀ t, MeasurableSpace (E t)]
    (s : S) (ts : List (Ioi s)) (A : ∀ t, Set (E t)) :
    {y : FuturePath E s | ∀ t : Ioi s, t.val ∈ ts.map Subtype.val → y t ∈ A t.val} =
      {y | ∀ t ∈ ts, y t ∈ A t.val} := by
  simp only [List.mem_map_of_injective Subtype.val_injective]

/-- Dynkin §9.1, (9.2): the transition rows from a fixed state determine one
probability law on the strict future path space. -/
theorem existsUnique_futureLaw_provider {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p) (s : S) (x : E s) :
    ∃! Q : ProbabilityMeasure (FuturePath E s), IsFutureLaw p s x Q := by
  classical
  -- Extend the coherent entrance rows by the sealed Kolmogorov theorem.
  obtain ⟨Q, hQ⟩ := exists_futureEntrance_extension p hp s x
  have hfuture : IsFutureLaw p s x Q := by
    intro ts ht A hA
    have htimes : ∀ t ∈ ts, s < t :=
      (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp ht)).1
    let us : List (Ioi s) := ts.attachWith (fun t => s < t) htimes
    have hmap : us.map Subtype.val = ts := List.attachWith_map_subtype_val htimes
    have hu : us.IsChain (· < ·) :=
      (List.isChain_map Subtype.val).1 (hmap ▸ ht.tail)
    have hsu : (s :: us.map Subtype.val).IsChain (· < ·) := hmap ▸ ht
    have heval := futureEntrance_extension_rectangle p hp s x Q hQ us hu A hA hsu
    rw [← future_rectangle s us A] at heval
    simpa only [hmap] using heval
  refine ⟨Q, hfuture, ?_⟩
  intro R hR
  -- Ordered rectangles generate the future product field, so they determine its law.
  apply eq_of_ordered_cylinder_eq R Q
  intro ts ht B hB
  let A (t : S) : Set (E t) := if h : s < t then B ⟨t, h⟩ else univ
  have hA (t : S) : MeasurableSet (A t) := by
    dsimp only [A]
    split
    · exact hB _
    · exact MeasurableSet.univ
  have hts := future_chain s ts ht
  have hAt (t : Ioi s) : A t.val = B t := dite_eq_left t.property
  have hevent : {y : FuturePath E s | ∀ t ∈ ts, y t ∈ B t} =
      {y | ∀ t : Ioi s, t.val ∈ ts.map Subtype.val → y t ∈ A t.val} := by
    rw [future_rectangle]
    simp only [hAt]
  rw [hevent, hR _ hts A hA, hfuture _ hts A hA]

end ExtremeDecomposition

end
