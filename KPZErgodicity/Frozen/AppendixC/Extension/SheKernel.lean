module

public import KPZErgodicity.Frozen.AppendixC.Extension.SampleProbabilityDefinition
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `SHE-kernel`: the physical-evolution law, on the derived full-measure domain. -/
noncomputable def sheKernel {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (t : Set.Ici S) (f : State) : Measure State :=
  Measure.map (fun ω => sols M S t ω f) (sampleProbability M)

end KPZErgodicity.AppendixCExtension

end
