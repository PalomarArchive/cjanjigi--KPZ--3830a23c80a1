module

public import KPZErgodicity.Frozen.AppendixB.SpatialNorm

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The two-endpoint supremum in `lm:Bus54` on a norm window of radius R.
Extended nonnegative values retain the meaning of an unbounded supremum;
no measurability of this uncountable supremum is asserted. -/
noncomputable def shapeErrorSup {d : ℕ} {Ω : Type*} (ν : SpatialNorm d)
    (F : Ω → Space d → Space d → ℝ) (m : Space d) (ω : Ω) (R : ℝ≥0) : ℝ≥0∞ :=
  ⨆ q : {q : Space d × Space d // max (ν.val q.1) (ν.val q.2) ≤ (R : ℝ)},
    ENNReal.ofReal |F ω q.val.1 q.val.2 -
      ∑ i, m i * (q.val.2 i - q.val.1 i)|

end KPZErgodicity.AppendixB

end
