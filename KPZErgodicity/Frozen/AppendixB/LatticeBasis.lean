module

public import KPZErgodicity.Frozen.AppendixB.Lattice

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The lattice generator e_i in `app:stscc`. -/
def latticeBasis {d : ℕ} (i : Fin d) : Lattice d := Pi.single i 1

end KPZErgodicity.AppendixB

end
