module

public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IsStationaryMarkovLaw
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions
public import ExtremeDecomposition.Proofs.MarkovCylinderFormula
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §12.2 and (10.1) with `h = 1`: the ordered cylinder formula for a
stationary Markov law integrates its transition cylinder against the common marginal. -/
theorem stationaryMarkovLaw_cylinder_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) (ν : stationaryDistributions p)
    (P : ProbabilityMeasure (ℤ → E)) (hP : IsStationaryMarkovLaw p ν.val P)
    (t : ℤ) (ts : List ℤ) (ht : (t :: ts).IsChain (· < ·))
    (A : ℤ → Set E) (hA : ∀ s, MeasurableSet (A s)) :
    Measurable (fun x => cylinderKernel (discreteTransitions p) A hA t ts ht x Set.univ) ∧
      (P : Measure (ℤ → E)) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
        ∫⁻ x in A t, cylinderKernel (discreteTransitions p) A hA t ts ht x Set.univ
          ∂(ν.val : Measure E) := by
  -- Apply (9.4) to the ordered cylinder of the given Markov law.
  have hcylinder := markovLaw_ordered_cylinder (discreteTransitions p) P hP.1.1
    t ts ht A hA
  -- Substitute the constant entrance marginal characterized in §12.2.
  have hmarginal : P.map (processCoordinate t) = ν.val := hP.2 t
  rw [hmarginal] at hcylinder
  exact hcylinder

end ExtremeDecomposition

end
