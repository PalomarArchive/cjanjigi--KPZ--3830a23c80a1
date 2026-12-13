module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeShift
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeTransitions

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def rationalTimeStationaryMarkovLaws {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) :
    Set (ProbabilityMeasure (ProcessPath (fun _ : ℚ => E))) :=
  {P | P ∈ markovLaws (rationalTimeTransitions p) ∧
    ∀ q : ℚ, MeasurePreserving (rationalTimeShift q) (P : Measure (ℚ → E)) (P : Measure (ℚ → E))}

end ExtremeDecomposition

end
