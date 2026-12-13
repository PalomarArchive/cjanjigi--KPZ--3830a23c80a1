module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsRegularSample

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `b403-old`, `b419`: samples whose fixed translate is on that domain. -/
abbrev ShiftedSample {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (u : ℝ) :=
  {ω : Ω // IsRegularSample M (M.noiseShift u ω)}

end KPZErgodicity.AppendixCExtension

end
