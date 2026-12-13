module

public import KPZErgodicity.Frozen.AppendixB.LatticeCast
public import KPZErgodicity.Frozen.AppendixB.LatticeAction

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Shift covariance from `app:stscc`, on one measurable full event for all
real endpoint pairs and all lattice shifts. The additivity event may differ. -/
def is_shift_covariant {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : LatticeAction d Ω)
    (F : Ω → Space d → Space d → ℝ) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
    ∀ ω ∈ E, ∀ x y (z : Lattice d),
      F ω (x + latticeCast z) (y + latticeCast z) = F (T.shift z ω) x y

end KPZErgodicity.AppendixB

end
