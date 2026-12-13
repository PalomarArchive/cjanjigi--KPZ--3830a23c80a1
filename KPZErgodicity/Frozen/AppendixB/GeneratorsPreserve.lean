module

public import KPZErgodicity.Frozen.AppendixB.LatticeBasis
public import KPZErgodicity.Frozen.AppendixB.LatticeAction

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Generator invariance of P in `app:stscc`; invariance under all shifts is
a consequence of the action laws, rather than an additional premise. -/
def generators_preserve {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : LatticeAction d Ω) : Prop :=
  ∀ i : Fin d, MeasurePreserving (T.shift (latticeBasis i)) P P

end KPZErgodicity.AppendixB

end
