module

public import KPZErgodicity.Frozen.AppendixB.LatticeBasis
public import KPZErgodicity.Frozen.AppendixB.LatticeAction

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The coordinate invariant sigma-algebra I_i in `app:stscc`: measurable
events fixed literally by inverse image under T_(e_i). -/
abbrev coordinateInvariant {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (T : LatticeAction d Ω) (i : Fin d) : MeasurableSpace Ω :=
  MeasurableSpace.invariants (T.shift (latticeBasis i))

end KPZErgodicity.AppendixB

end
