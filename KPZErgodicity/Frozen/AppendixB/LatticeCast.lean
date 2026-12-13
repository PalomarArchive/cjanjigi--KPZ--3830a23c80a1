module

public import KPZErgodicity.Frozen.AppendixB.Lattice
public import KPZErgodicity.Frozen.AppendixB.Space

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The inclusion of Z^d into R^d in `app:stscc`. -/
def latticeCast {d : ℕ} (z : Lattice d) : Space d := fun i => (z i : ℝ)

end KPZErgodicity.AppendixB

end
