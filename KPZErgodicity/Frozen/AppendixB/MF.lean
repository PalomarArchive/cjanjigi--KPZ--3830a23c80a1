module

public import KPZErgodicity.Frozen.AppendixB.CoordinateInvariant
public import KPZErgodicity.Frozen.AppendixB.Edge

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The conditional drift m(F) of `app:stscc`. Its domain explicitly requires
integrable coordinate increments, so the conditional expectations have their
usual meaning. The sum is over the real coordinate basis. -/
noncomputable def mF {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : LatticeAction d Ω) (F : Ω → Space d → Space d → ℝ)
    (_hInt : ∀ i, Integrable (edge F i) P) : Ω → Space d :=
  fun ω => ∑ i, P[edge F i | coordinateInvariant T i] ω • basisVector i

end KPZErgodicity.AppendixB

end
