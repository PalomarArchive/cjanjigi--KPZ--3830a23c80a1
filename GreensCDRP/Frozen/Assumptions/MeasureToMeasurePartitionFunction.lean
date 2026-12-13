module

public import GreensCDRP.Frozen.Assumptions.Superposition

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

noncomputable def measureToMeasurePartitionFunction (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (β s t : ℝ) (h : s < t) (μ ζ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, superposition z β s t x h μ ∂ζ

end GreensCDRP

end
