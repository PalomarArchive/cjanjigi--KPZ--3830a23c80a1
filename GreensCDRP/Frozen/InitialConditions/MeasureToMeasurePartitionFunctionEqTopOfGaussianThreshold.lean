-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.InitialConditions.Provider.Explosion

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

theorem measureToMeasurePartitionFunction_eq_top_of_gaussian_threshold :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (μ ζ : Measure ℝ)
        [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ],
        μ ≠ 0 → ζ ≠ 0 → ∀ (s t : ℝ) (h : s < t),
        ENNReal.ofReal (1 / (2 * (t - s))) <
          (⨆ (a : ℝ) (_ : 0 < a)
            (_ : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * y ^ 2))) ∂μ) = ∞ ∨
              (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂ζ) = ∞),
            ENNReal.ofReal a) →
          ∀ β : ℝ, measureToMeasurePartitionFunction (Z ω) β s t h μ ζ = ∞ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.measureToMeasurePartitionFunction_eq_top_of_gaussian_threshold
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
