module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.PastLE

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

noncomputable abbrev realTimeTailField (E : Type*) [MeasurableSpace E] :
    MeasurableSpace (ProcessPath (fun _ : ℝ => E)) :=
  ⨅ s : ℝ, pastLE (fun _ : ℝ => E) s

end ExtremeDecomposition

end
