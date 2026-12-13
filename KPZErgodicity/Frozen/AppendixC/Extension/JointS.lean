module

public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS
public import KPZErgodicity.Frozen.AppendixC.Extension.CoSheS
public import KPZErgodicity.Frozen.AppendixC.Extension.BS

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `sec:unique`: the joint pair with its shared Green-field sample. -/
noncomputable def jointS {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (z : Sample M × State) : GammaS S :=
  (coSheS M S z.1.1, bS M S z.1 z.2)

end KPZErgodicity.AppendixCExtension

end
