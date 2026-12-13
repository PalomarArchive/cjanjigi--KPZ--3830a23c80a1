module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.HasSupportLimitProperty
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.HasSupportClosureProperty

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def IsSupportSystem {Ω : Type*} [m : MeasurableSpace Ω] (W : Set (Ω → ℝ)) : Prop :=
  W.Countable ∧ (∀ f ∈ W, IsBoundedMeasurable m f) ∧
    HasSupportLimitProperty W ∧ HasSupportClosureProperty m W

end ExtremeDecomposition

end
