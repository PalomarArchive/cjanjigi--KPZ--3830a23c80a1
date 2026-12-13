module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeMarkovLaws
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousPathShift
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousPathToProduct

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

def continuousStationaryMarkovLaws {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) : Set (ProbabilityMeasure (ContinuousMarkovPath E)) :=
  {P | P.map continuousPathToProduct ∈ realTimeMarkovLaws p ∧
    ∀ t : ℝ, MeasurePreserving (continuousPathShift t)
      (P : Measure (ContinuousMarkovPath E)) (P : Measure (ContinuousMarkovPath E))}

end ExtremeDecomposition

end
