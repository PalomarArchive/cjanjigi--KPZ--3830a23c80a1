module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def realTimeShift {E : Type*} (t : ℝ) (ω : ProcessPath (fun _ : ℝ => E)) :
    ProcessPath (fun _ : ℝ => E) := fun s => ω (s + t)

end ExtremeDecomposition

end
