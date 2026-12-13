module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsRegularPath

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `solve-SHE`: the simultaneous domain for all initial times and admissible densities. -/
def IsRegularSample {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (ω : Ω) : Prop :=
  ∀ S f, IsRegularPath M S ω f

end KPZErgodicity.AppendixCExtension

end
