module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeTransitions

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

abbrev realTimeMarkovLaws {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) := markovLaws (realTimeTransitions p)

end ExtremeDecomposition

end
