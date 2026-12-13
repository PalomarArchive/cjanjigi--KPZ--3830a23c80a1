module

public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.InitialConditions.PartitionFinite

/-!
# Finite positive partition functions

Strict positivity and finiteness for admissible pairs of initial measures (`prop:IC:1`).
-/

public section
namespace GreensCDRP.Provider
open MeasureTheory
open scoped ENNReal
universe u

/-- Strict positivity and finiteness for admissible pairs of initial measures (`prop:IC:1`). -/
theorem measureToMeasurePartitionFunction_pos_lt_top :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ μ ζ : Measure ℝ, (μ, ζ) ∈ icmm 4 →
        ∀ (s t β : ℝ) (h : s < t),
          0 < measureToMeasurePartitionFunction (Z ω) β s t h μ ζ ∧
          measureToMeasurePartitionFunction (Z ω) β s t h μ ζ < ∞ := by
  exact GreensCDRP.isRnField_measurePartition_pos_lt_top

end GreensCDRP.Provider
end
