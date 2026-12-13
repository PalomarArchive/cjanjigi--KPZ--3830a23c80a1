module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def IsRealTimeStationaryMarkovLaw {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (ν : ProbabilityMeasure E)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E))) : Prop :=
  P ∈ realTimeStationaryMarkovLaws p ∧ ∀ t : ℝ, P.map (processCoordinate t) = ν

end ExtremeDecomposition

end
