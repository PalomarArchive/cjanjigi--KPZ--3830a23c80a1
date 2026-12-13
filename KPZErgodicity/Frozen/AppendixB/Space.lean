module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The endpoint space R^d in `app:stscc`, with its usual product Borel structure.
Its order is the coordinatewise order used in the appendix. -/
abbrev Space (d : ℕ) := Fin d → ℝ

end KPZErgodicity.AppendixB

end
