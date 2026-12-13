module

public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsSupportSystem

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def IsBSpace (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  ∃ W : Set (Ω → ℝ), IsSupportSystem W

end ExtremeDecomposition

end
