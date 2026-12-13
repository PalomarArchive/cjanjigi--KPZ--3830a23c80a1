module

public import ExtremeDecomposition.Proofs.MarkovCylinderFormula

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin (9.4): integrating the one-step transition against the first marginal
produces the later marginal. -/
theorem markovLaw_marginal_bind {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E)
    (P : ProbabilityMeasure (ProcessPath E)) (hP : P ∈ markovLaws p)
    {s t : S} (hst : s < t) :
    (P.map (processCoordinate s) : Measure (E s)).bind (p s t hst) =
      (P.map (processCoordinate t) : Measure (E t)) := by
  classical
  apply Measure.ext
  intro B hB
  -- Apply the ordered two-time formula with an unrestricted first event.
  let A : ∀ r, Set (E r) := fun r => if h : r = t then h ▸ B else Set.univ
  have hA : ∀ r, MeasurableSet (A r) := by
    intro r
    by_cases h : r = t
    · subst r
      simpa only [A, dite_eq_left rfl] using hB
    · simp only [A, dite_eq_right h, MeasurableSet.univ]
  have hAt : A t = B := by simp only [A, dite_eq_left rfl]
  have hAs : A s = Set.univ := by simp only [A, dite_eq_right (ne_of_lt hst)]
  have hchain : (s :: [t]).IsChain (· < ·) := by simp [hst]
  have hc := (markovLaw_ordered_cylinder p P hP s [t] hchain A hA).2
  have hevent : {ω : ProcessPath E | ∀ r ∈ s :: [t], ω r ∈ A r} =
      processCoordinate t ⁻¹' B := by
    ext ω
    simp only [List.mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_eq_or_imp, hAs, hAt,
      Set.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_preimage, processCoordinate]
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ => trivial⟩⟩
  -- The terminal discard kernel leaves exactly the transition's event mass.
  have hkernel (x : E s) : cylinderKernel p A hA s [t] hchain x Set.univ =
      p s t hst x B := by
    simp [cylinderKernel, Kernel.comp_discard', Kernel.restrict_apply, hAt]
  -- Evaluate bind and the coordinate pushforward on the measurable event.
  rw [hevent, hAs, Measure.restrict_univ] at hc
  simp_rw [hkernel] at hc
  rw [Measure.bind_apply hB (p s t hst).measurable.aemeasurable]
  rw [ProbabilityMeasure.toMeasure_map (f := processCoordinate t),
    Measure.map_apply (show Measurable (processCoordinate (E := E) t) from measurable_pi_apply t) hB]
  exact hc.symm

end ExtremeDecomposition

end
