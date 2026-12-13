module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.PastLE

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

abbrev rationalTimeTailField (E : Type*) [MeasurableSpace E] :
    MeasurableSpace (ProcessPath (fun _ : ℚ => E)) :=
  ⨅ s : ℚ, pastLE (fun _ : ℚ => E) s

end ExtremeDecomposition

end
