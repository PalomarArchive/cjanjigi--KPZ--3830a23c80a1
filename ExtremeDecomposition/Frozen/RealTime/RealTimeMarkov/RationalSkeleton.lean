module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

def rationalSkeleton {E : Type*} (ω : ProcessPath (fun _ : ℝ => E)) :
    ProcessPath (fun _ : ℚ => E) := fun q => ω (q : ℝ)

end ExtremeDecomposition

end
