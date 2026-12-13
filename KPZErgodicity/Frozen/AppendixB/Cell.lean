module

public import KPZErgodicity.Frozen.AppendixB.LatticeCast
public import KPZErgodicity.Frozen.AppendixB.OneVector

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The closed lattice cell k <= x <= k+1 in `sup b`; the inequalities use
the coordinatewise order on R^d. -/
def cell {d : ℕ} (k : Lattice d) : Set (Space d) :=
  {x | latticeCast k ≤ x ∧ x ≤ latticeCast k + oneVector d}

end KPZErgodicity.AppendixB

end
