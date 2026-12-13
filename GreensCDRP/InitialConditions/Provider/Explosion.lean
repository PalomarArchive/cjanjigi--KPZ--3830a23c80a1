module

public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.InitialConditions.GaussianExplosion

/-!
# Explosion beyond admissibility

The partition function diverges beyond the Gaussian integrability threshold (`prop:IC:ICMsharp`).
-/


public section
namespace GreensCDRP.Provider
open MeasureTheory
open scoped ENNReal
universe u

/-- The partition function diverges beyond the Gaussian integrability threshold
(`prop:IC:ICMsharp`). -/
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
  by exact GreensCDRP.isRnField_measurePartition_eq_top_of_gaussian_threshold

end GreensCDRP.Provider
end
