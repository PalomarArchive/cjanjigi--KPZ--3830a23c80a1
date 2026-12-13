module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def rationalTimeShift {E : Type*} (q : ℚ) (ω : ProcessPath (fun _ : ℚ => E)) :
    ProcessPath (fun _ : ℚ => E) := fun s => ω (s + q)

end ExtremeDecomposition

end
