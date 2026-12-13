module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def stationaryDistributionMeasures {E : Type*} [MeasurableSpace E] (p : MarkovKernel E) :
    Set (Measure E) :=
  (fun ν : ProbabilityMeasure E => (ν : Measure E)) '' stationaryDistributions p

end ExtremeDecomposition

end
