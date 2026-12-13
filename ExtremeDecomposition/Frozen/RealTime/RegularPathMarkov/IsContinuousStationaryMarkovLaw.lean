module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLaws

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

def IsContinuousStationaryMarkovLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (ν : ProbabilityMeasure E)
    (P : ProbabilityMeasure (ContinuousMarkovPath E)) : Prop :=
  P ∈ continuousStationaryMarkovLaws p ∧ ∀ t : ℝ, P.map (fun ω => ω t) = ν

end ExtremeDecomposition

end
