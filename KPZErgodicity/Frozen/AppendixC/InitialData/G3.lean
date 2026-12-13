module

public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace KPZErgodicity.AppendixC

open Filter
open scoped Topology

noncomputable section

/-- `G3` of `specialW`: the two-sided extended upper slope is nonpositive. -/
def g3 (g : ℝ → PositiveReal) : Prop :=
  Filter.limsup (fun x : {x : ℝ // x ≠ 0} =>
    ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal))
    (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |(x : ℝ)|) atTop) ≤ 0

end

end KPZErgodicity.AppendixC

end
