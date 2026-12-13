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

/-- `W1` of `def:initF`: the normalized cone infimum has nonnegative lower limit.
The infimum and lower limit take values in the extended reals. -/
def w1 (f : InitialDatum) (lam δ₀ : ℝ) : Prop :=
  0 ≤ Filter.liminf (fun r : NegativeReal =>
    ((|(r : ℝ)|⁻¹ : ℝ) : EReal) *
      ⨅ (x : ℝ) (_ : |x / (r : ℝ) + lam| ≤ δ₀),
        ((Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x : ℝ) : EReal))
    negativeInfinity

end

end KPZErgodicity.AppendixC

end
