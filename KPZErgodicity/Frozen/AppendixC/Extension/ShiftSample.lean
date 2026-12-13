module

public import KPZErgodicity.Frozen.AppendixC.Extension.Sample
public import KPZErgodicity.Frozen.AppendixC.Extension.ShiftedSample

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `b403-old`: the source shift on its actual guarded sample domain. -/
def shiftSample {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (u : ℝ) (ω : ShiftedSample M u) : Sample M :=
  ⟨M.noiseShift u ω.1, ω.2⟩

end KPZErgodicity.AppendixCExtension

end
