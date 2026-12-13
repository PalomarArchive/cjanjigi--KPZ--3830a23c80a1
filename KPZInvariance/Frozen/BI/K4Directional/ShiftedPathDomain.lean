module

public import KPZInvariance.Frozen.BI.K4Directional.ShiftedPathPartition

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def shiftedPathDomain {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (L c : X → ℝ) : Set ℝ :=
  {a | 0 < shiftedPathPartition μ L c a ∧ shiftedPathPartition μ L c a < ⊤}

end KPZInvariance

end
