module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLaws

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

def continuousStationaryMarkovMeasures {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) : Set (Measure (ContinuousMarkovPath E)) :=
  (fun P : ProbabilityMeasure (ContinuousMarkovPath E) => (P : Measure _)) ''
    continuousStationaryMarkovLaws p

end ExtremeDecomposition

end
