module

public import KPZErgodicity.Frozen.AppendixC.Extension.SampleProbabilityDefinition
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `subsec:ergodic`: the forward state-path distribution under independent initialization. -/
noncomputable def forwardStateLaw {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) :
    Measure (Set.Ici (0 : ℝ) → State) := Measure.map
  (fun z : Sample M × State => fun t => sols M 0 t z.1 z.2) ((sampleProbability M).prod P)

end KPZErgodicity.AppendixCExtension

end
