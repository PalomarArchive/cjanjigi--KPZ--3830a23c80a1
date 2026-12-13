module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.NegativeInfinity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace KPZErgodicity.AppendixC

open Filter

noncomputable section

/-- The exterior condition of `W''` in `def:initF` at slope zero. -/
def w_zero_tail (f : InitialDatum) (δ : ℝ) : Prop :=
  Filter.limsup (fun r : NegativeReal =>
    ⨆ (x : ℝ) (_ : δ * |(r : ℝ)| ≤ |x|),
      ((Real.log (f ⟨r, r.property.le⟩ x : ℝ) /
        (|(r : ℝ)| + |x|) : ℝ) : EReal)) negativeInfinity ≤ 0

end

end KPZErgodicity.AppendixC

end
