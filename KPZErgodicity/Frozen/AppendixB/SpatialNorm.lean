module

public import KPZErgodicity.Frozen.AppendixB.Space

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Any norm allowed by `app:stscc`, represented by a real seminorm that
vanishes only at zero. This leaves the endpoint Borel structure unchanged. -/
abbrev SpatialNorm (d : ℕ) :=
  {ν : Seminorm ℝ (Space d) // ∀ x, ν x = 0 → x = 0}

end KPZErgodicity.AppendixB

end
