module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessCoordinate
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryMarkovLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsStationaryMarkovLaw {E : Type*} [MeasurableSpace E] (p : MarkovKernel E)
    (ν : ProbabilityMeasure E) (P : ProbabilityMeasure (ℤ → E)) : Prop :=
  P ∈ stationaryMarkovLaws p ∧ ∀ t : ℤ, P.map (processCoordinate t) = ν

end ExtremeDecomposition

end
