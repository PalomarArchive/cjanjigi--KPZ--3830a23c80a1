module

public import KPZErgodicity.Frozen.AppendixB.Space

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The real coordinate vector e_i in `app:stscc`. -/
def basisVector {d : ℕ} (i : Fin d) : Space d := Pi.single i 1

end KPZErgodicity.AppendixB

end
