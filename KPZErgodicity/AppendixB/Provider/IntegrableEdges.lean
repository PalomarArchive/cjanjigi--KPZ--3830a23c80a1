module

public import KPZErgodicity.Frozen.AppendixB.Edge

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The coordinate moment premise of `sup b` implies the integrability needed
to evaluate m(F). This routine domain check also covers the empty dimension. -/
theorem integrable_edges_provider {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → Space d → Space d → ℝ) {p : ℝ} (hp : (d : ℝ) < p)
    (hEdge : ∀ i, MemLp (edge F i) (ENNReal.ofReal p) P) :
    ∀ i, Integrable (edge F i) P := by
  intro i
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have hp1 : (1 : ℝ) ≤ p := (Nat.one_le_cast.mpr hd).trans hp.le
  exact (hEdge i).integrable (ENNReal.one_le_ofReal.mpr hp1)

end KPZErgodicity.AppendixB

end
