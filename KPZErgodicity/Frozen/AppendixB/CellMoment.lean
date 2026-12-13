module

public import KPZErgodicity.Frozen.AppendixB.CellSup

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The literal Borel L^d reading of the cell premise in `sup b`.
The finiteness guard precedes use of the finite representative in `MemLp`.
The alternative completed L^d reading remains an author question. -/
def cell_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → Space d → Space d → ℝ)
    (k : Lattice d) : Prop :=
  Measurable (cellSup F k) ∧
    (∀ᵐ ω ∂P, cellSup F k ω < ∞) ∧
      MemLp (fun ω => (cellSup F k ω).toReal) (d : ℝ≥0∞) P

end KPZErgodicity.AppendixB

end
