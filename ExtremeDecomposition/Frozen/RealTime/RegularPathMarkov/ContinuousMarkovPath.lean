module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

abbrev ContinuousMarkovPath (E : Type*) [TopologicalSpace E] := C(ℝ, E)

end ExtremeDecomposition

end
