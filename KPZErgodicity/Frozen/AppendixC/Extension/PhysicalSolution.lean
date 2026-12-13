module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import GreensCDRP.Frozen.Assumptions.Superposition

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `NEind`: literal extended-valued physical solution, with the prescribed initial value. -/
noncomputable def physicalSolution {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (t : Set.Ici S)
    (ω : Ω) (f : Profile) (x : ℝ) : ℝ≥0∞ :=
  if h : S < t.1 then GreensCDRP.superposition (M.green ω) 1 S t.1 x h (density f)
  else ENNReal.ofReal (f.1 x)

end KPZErgodicity.AppendixCExtension

end
