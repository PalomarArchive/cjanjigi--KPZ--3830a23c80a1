module

public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal
public import KPZErgodicity.Frozen.AppendixC.InitialData.NegativeInfinity
public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveInfinity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace KPZErgodicity.AppendixC

open Filter
open scoped Topology

noncomputable section

/-- `G2` of `specialW`: the left absolute slope is `|λ|` and the right tail is smaller. -/
def g2 (g : ℝ → PositiveReal) (lam : ℝ) : Prop :=
  Tendsto (fun x : NegativeReal => Real.log (g x : ℝ) / |(x : ℝ)|)
    negativeInfinity (𝓝 |lam|) ∧
  Filter.limsup (fun x : PositiveReal =>
    ((Real.log (g x : ℝ) / (x : ℝ) : ℝ) : EReal)) positiveInfinity < ((|lam| : ℝ) : EReal)

end

end KPZErgodicity.AppendixC

end
