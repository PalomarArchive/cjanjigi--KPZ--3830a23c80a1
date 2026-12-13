module

public import KPZErgodicity.Frozen.AppendixB.Cell

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The cell supremum of |F(0,x)| in `sup b`, with extended nonnegative
values so an unbounded sample never receives a default real value. -/
noncomputable def cellSup {d : ℕ} {Ω : Type*} (F : Ω → Space d → Space d → ℝ)
    (k : Lattice d) (ω : Ω) : ℝ≥0∞ :=
  ⨆ x : cell k, ENNReal.ofReal |F ω 0 x|

end KPZErgodicity.AppendixB

end
