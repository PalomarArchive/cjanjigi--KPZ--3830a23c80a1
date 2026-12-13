module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.DiscreteTransitions
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IntegerShift

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def stationaryMarkovLaws {E : Type*} [MeasurableSpace E] (p : MarkovKernel E) :
    Set (ProbabilityMeasure (ℤ → E)) :=
  {P | P ∈ markovLaws (discreteTransitions p) ∧
    ∀ k : ℤ, MeasurePreserving (integerShift k) (P : Measure (ℤ → E)) (P : Measure (ℤ → E))}

end ExtremeDecomposition

end
