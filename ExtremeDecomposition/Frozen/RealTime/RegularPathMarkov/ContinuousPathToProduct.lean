module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousMarkovPath

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

def continuousPathToProduct {E : Type*} [TopologicalSpace E]
    (ω : ContinuousMarkovPath E) : ProcessPath (fun _ : ℝ => E) := fun t => ω t

end ExtremeDecomposition

end
