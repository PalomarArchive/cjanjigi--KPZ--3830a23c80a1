module

public import KPZErgodicity.Frozen.AppendixD.TestIntegral

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The vague topology in `sec:quotient`: the initial topology of all real compact-test
integrals. Each coordinate carries the integrability certificate in `testIntegral`. -/
@[instance_reducible]
noncomputable def vagueTopology : TopologicalSpace PositiveRadonMeasure :=
  ⨅ ψ : C_c(ℝ, ℝ), TopologicalSpace.induced
    (fun μ : PositiveRadonMeasure => (testIntegral μ ψ).1) inferInstance

end KPZErgodicity.AppendixD

end
