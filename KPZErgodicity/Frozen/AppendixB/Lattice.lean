module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The lattice Z^d in `app:stscc`, with coordinates indexed by `Fin d`. -/
abbrev Lattice (d : ℕ) := Fin d → ℤ

end KPZErgodicity.AppendixB

end
