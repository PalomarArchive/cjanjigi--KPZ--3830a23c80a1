module

public import KPZErgodicity.Frozen.AppendixC.Extension.RestrictS
public import KPZErgodicity.Frozen.AppendixC.Extension.PS

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `pr:bfP3`: a probability law with every prescribed future restriction. -/
def IsExtension {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) (Q : Measure Gamma) : Prop :=
  IsProbabilityMeasure Q ∧ ∀ S : ℝ, Measure.map (restrictS S) Q = pS M P S

end KPZErgodicity.AppendixCExtension

end
