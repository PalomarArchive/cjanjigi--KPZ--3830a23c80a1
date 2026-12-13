module

public import KPZErgodicity.Frozen.AppendixC.Extension.SampleProbabilityDefinition
public import KPZErgodicity.Frozen.AppendixC.Extension.JointS

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `sec:unique`: P_S, the joint law under independent initialization. -/
noncomputable def pS {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) (S : ℝ) : Measure (GammaS S) :=
  Measure.map (jointS M S) ((sampleProbability M).prod P)

end KPZErgodicity.AppendixCExtension

end
