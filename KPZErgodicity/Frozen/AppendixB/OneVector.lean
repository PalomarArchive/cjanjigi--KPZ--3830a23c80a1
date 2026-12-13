module

public import KPZErgodicity.Frozen.AppendixB.Space

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The vector with every coordinate equal to one in `app:stscc`. -/
def oneVector (d : ℕ) : Space d := fun _ => 1

end KPZErgodicity.AppendixB

end
