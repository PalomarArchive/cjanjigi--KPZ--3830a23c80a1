module

public import KPZInvariance.Frozen.BI.K4Directional.ShiftedPathWeight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def shiftedPathPartition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (L c : X → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ X₁, ENNReal.ofReal (shiftedPathWeight L c a X₁) ∂μ

end KPZInvariance

end
