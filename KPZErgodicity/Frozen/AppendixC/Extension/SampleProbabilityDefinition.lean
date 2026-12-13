module

public import KPZErgodicity.Frozen.AppendixC.Extension.Sample

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `app:extend`: pull back P to the physical-path domain; full mass is a theorem below. -/
noncomputable def sampleProbability {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) : Measure (Sample M) :=
  M.probability.comap Subtype.val

end KPZErgodicity.AppendixCExtension

end
