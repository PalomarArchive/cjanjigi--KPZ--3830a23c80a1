module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.NegativeInfinity
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- The core condition of `W''` in `def:initF`.
The author's Q1 ruling of 2026-12-10 requires core integrability and finiteness
at all sufficiently negative times, with the same radius `c`. The normalized
lower limit retains the extended integral and logarithm. -/
def w_zero_core (f : InitialDatum) (c : ℝ) : Prop :=
  (∀ᶠ r : NegativeReal in negativeInfinity,
    IntegrableOn (fun x => (f ⟨r, r.property.le⟩ x : ℝ)) (Icc (-c) c) volume ∧
      (∫⁻ x in Icc (-c) c, ENNReal.ofReal (f ⟨r, r.property.le⟩ x : ℝ)) < ⊤) ∧
  0 ≤ Filter.liminf (fun r : NegativeReal =>
    ((|(r : ℝ)|⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in Icc (-c) c,
        ENNReal.ofReal (f ⟨r, r.property.le⟩ x : ℝ))) negativeInfinity

end

end KPZErgodicity.AppendixC

end
