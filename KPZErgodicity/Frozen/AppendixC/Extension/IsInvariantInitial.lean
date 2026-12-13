module

public import KPZErgodicity.Frozen.AppendixC.Extension.SampleProbabilityDefinition
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `subsec:ergodic`, `SHE-kernel`: preservation of every evolved marginal. -/
def is_invariant_initial {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 ≤ t, Measure.map
    (fun z : Sample M × State => sols M 0 ⟨t, ht⟩ z.1 z.2) ((sampleProbability M).prod P) = P

end KPZErgodicity.AppendixCExtension

end
