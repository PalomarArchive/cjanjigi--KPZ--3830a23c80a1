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

/-- `W2` of `def:initF`: the same-sign exterior has nonpositive upper limit. -/
def w2 (f : InitialDatum) (lam δ : ℝ) : Prop :=
  Filter.limsup (fun r : NegativeReal =>
    ⨆ (x : ℝ) (_ : 0 ≤ lam * x) (_ : δ ≤ |x / (r : ℝ) + lam|),
      (((Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x) /
        (|(r : ℝ)| + |x|) : ℝ) : EReal)) negativeInfinity ≤ 0

end

end KPZErgodicity.AppendixC

end
