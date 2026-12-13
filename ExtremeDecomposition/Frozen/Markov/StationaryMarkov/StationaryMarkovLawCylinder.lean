-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.List.Chain
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.CylinderKernel
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.DiscreteTransitions
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IsStationaryMarkovLaw
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryMarkovLawCylinder

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem stationaryMarkovLaw_cylinder {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) (ν : stationaryDistributions p)
    (P : ProbabilityMeasure (ℤ → E)) (hP : IsStationaryMarkovLaw p ν.val P)
    (t : ℤ) (ts : List ℤ) (ht : (t :: ts).IsChain (· < ·))
    (A : ℤ → Set E) (hA : ∀ s, MeasurableSet (A s)) :
    Measurable (fun x => cylinderKernel (discreteTransitions p) A hA t ts ht x Set.univ) ∧
      (P : Measure (ℤ → E)) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
        ∫⁻ x in A t, cylinderKernel (discreteTransitions p) A hA t ts ht x Set.univ
          ∂(ν.val : Measure E) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.stationaryMarkovLaw_cylinder_provider p ν P hP t ts ht A hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
