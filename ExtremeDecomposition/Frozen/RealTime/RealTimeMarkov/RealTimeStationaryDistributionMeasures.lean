module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributions

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def realTimeStationaryDistributionMeasures {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) : Set (Measure E) :=
  (fun ν : ProbabilityMeasure E => (ν : Measure E)) '' realTimeStationaryDistributions p

end ExtremeDecomposition

end
