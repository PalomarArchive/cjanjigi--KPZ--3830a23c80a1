module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalSkeleton
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousPathToProduct

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

def continuousPathSkeleton {E : Type*} [TopologicalSpace E]
    (ω : ContinuousMarkovPath E) : ProcessPath (fun _ : ℚ => E) :=
  rationalSkeleton (continuousPathToProduct ω)

end ExtremeDecomposition

end
