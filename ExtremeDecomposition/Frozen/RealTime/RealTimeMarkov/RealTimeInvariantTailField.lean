module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeTailField
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeAEInvariantField

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

noncomputable abbrev realTimeInvariantTailField {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) : MeasurableSpace (ProcessPath (fun _ : ℝ => E)) :=
  realTimeTailField E ⊓ realTimeAEInvariantField p

end ExtremeDecomposition

end
