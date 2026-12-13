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

/-- `W3` of `def:initF`: the opposite-sign half-line, with its single slope witness `μ`. -/
def w3 (f : InitialDatum) (lam μ : ℝ) : Prop :=
  Filter.limsup (fun r : NegativeReal =>
    ⨆ (x : ℝ) (_ : lam * x ≤ 0),
      (((Real.log (f ⟨r, r.property.le⟩ x : ℝ) - μ * x) /
        (|(r : ℝ)| + |x|) : ℝ) : EReal)) negativeInfinity ≤ 0

end

end KPZErgodicity.AppendixC

end
