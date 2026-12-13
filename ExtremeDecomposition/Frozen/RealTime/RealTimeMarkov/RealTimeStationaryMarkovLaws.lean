module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeShift
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeMarkovLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def realTimeStationaryMarkovLaws {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) :
    Set (ProbabilityMeasure (ProcessPath (fun _ : ℝ => E))) :=
  {P | P ∈ realTimeMarkovLaws p ∧
    ∀ t : ℝ, MeasurePreserving (realTimeShift t) (P : Measure (ℝ → E)) (P : Measure (ℝ → E))}

end ExtremeDecomposition

end
