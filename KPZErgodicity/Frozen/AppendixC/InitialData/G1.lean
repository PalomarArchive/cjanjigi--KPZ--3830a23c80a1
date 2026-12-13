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

/-- `G1` of `specialW`: the right slope is `λ` and the opposite tail is strictly smaller. -/
def g1 (g : ℝ → PositiveReal) (lam : ℝ) : Prop :=
  Filter.limsup (fun x : NegativeReal =>
    ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal)) negativeInfinity < (lam : EReal) ∧
  Tendsto (fun x : PositiveReal => Real.log (g x : ℝ) / (x : ℝ))
    positiveInfinity (𝓝 lam)

end

end KPZErgodicity.AppendixC

end
