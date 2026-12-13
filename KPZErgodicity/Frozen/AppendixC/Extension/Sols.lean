module

public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixC.Extension.Sample

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `Sst`: literal normalized physical evolution on its derived valid domain. -/
noncomputable def sols {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (t : Set.Ici S) (ω : Sample M)
    (f : State) : State := normalize (solutionProfile M S t ω.1 f.1 ((ω.2 S f.1).valid t))

end KPZErgodicity.AppendixCExtension

end
