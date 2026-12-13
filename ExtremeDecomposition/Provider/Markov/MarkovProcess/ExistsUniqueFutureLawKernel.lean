module

public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsUniqueFutureLaw
public import ExtremeDecomposition.Proofs.OrderedCylinders

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin §9.1, (9.2): the future laws form a unique probability kernel
as the starting state varies. -/
theorem existsUnique_futureLawKernel_provider {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p) (s : S) :
    ∃! Q : {Q : Kernel (E s) (FuturePath E s) // IsMarkovKernel Q},
      ∀ x : E s, IsFutureLaw p s x ⟨Q.val x, Q.property.isProbabilityMeasure x⟩ := by
  classical
  -- Choose the unique law determined by the transition cylinders at each state.
  let F (x : E s) := (existsUnique_futureLaw_provider p hp s x).choose
  have hF (x : E s) : IsFutureLaw p s x (F x) :=
    (existsUnique_futureLaw_provider p hp s x).choose_spec.1
  -- Cylinder evaluations are kernel evaluations, hence measurable in the state.
  have hmeas : Measurable F := by
    apply measurable_of_ordered_cylinder_eval
    intro ts ht B hB
    let A (t : S) : Set (E t) := if h : s < t then B ⟨t, h⟩ else univ
    have hA (t : S) : MeasurableSet (A t) := by
      dsimp only [A]
      split
      · exact hB _
      · exact MeasurableSet.univ
    have hchain : (s :: ts.map Subtype.val).IsChain (· < ·) := by
      apply ((List.isChain_map Subtype.val).2 ht).cons
      intro t ht
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? ht)
      exact u.property
    have hevent : {y : FuturePath E s | ∀ t ∈ ts, y t ∈ B t} =
        {y | ∀ t : Ioi s, t.val ∈ ts.map Subtype.val → y t ∈ A t.val} := by
      simp only [List.mem_map_of_injective Subtype.val_injective]
      have hAt (t : Ioi s) : A t.val = B t := dite_eq_left t.property
      simp only [hAt]
    have heval (x : E s) := hF x (ts.map Subtype.val) hchain A hA
    simp_rw [hevent, heval]
    exact (cylinderKernel p A hA s (ts.map Subtype.val) hchain).measurable_coe
      MeasurableSet.univ
  -- Extend the measurable law map to a kernel on the full future field.
  let Q : Kernel (E s) (FuturePath E s) :=
    ⟨fun x => (F x : Measure (FuturePath E s)), measurable_subtype_coe.comp hmeas⟩
  have hQ : IsMarkovKernel Q := ⟨fun x => (F x).property⟩
  refine ⟨⟨Q, hQ⟩, hF, ?_⟩
  intro R hR
  -- Uniqueness of each future law gives equality of the kernel rows.
  apply Subtype.ext
  ext x : 1
  exact congrArg Subtype.val
    ((existsUnique_futureLaw_provider p hp s x).unique (hR x) (hF x))

end ExtremeDecomposition

end
