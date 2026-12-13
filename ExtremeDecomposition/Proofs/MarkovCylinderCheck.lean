module

public import ExtremeDecomposition.Proofs.MarkovCylinderCheckArbitrary

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin (9.2)–(9.4): on a countable time set, the ordered cylinder formulas
imply the Markov conditional law. -/
theorem mem_markovLaws_of_ordered_cylinders {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (P : ProbabilityMeasure (ProcessPath E))
    (h : ∀ (t : S) (ts : List S) (ht : (t :: ts).IsChain (· < ·))
      (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)),
      Measurable (fun x => cylinderKernel p A hA t ts ht x Set.univ) ∧
      (P : Measure (ProcessPath E))
          (Set.ofPred (fun ω => ∀ s ∈ t :: ts, ω s ∈ A s)) =
        ∫⁻ x, cylinderKernel p A hA t ts ht x Set.univ
          ∂((P.map (processCoordinate t) : Measure (E t)).restrict (A t))) :
    P ∈ markovLaws p := by
  -- Retain the finite-dimensional equalities from (9.2).
  have hcylinder : ∀ (t : S) (ts : List S) (ht : (t :: ts).IsChain (· < ·))
      (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)),
      (P : Measure (ProcessPath E))
          (Set.ofPred (fun ω => ∀ s ∈ t :: ts, ω s ∈ A s)) =
        ∫⁻ x, cylinderKernel p A hA t ts ht x Set.univ
          ∂((P.map (processCoordinate t) : Measure (E t)).restrict (A t)) :=
    fun t ts ht A hA => (h t ts ht A hA).2
  -- The shared cut-rectangle proof extends both generating classes to give (9.4).
  exact mem_markovLaws_of_ordered_cylinders_arbitrary p hp P hcylinder

end ExtremeDecomposition

end
