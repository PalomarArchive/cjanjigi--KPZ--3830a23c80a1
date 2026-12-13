module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceGapBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.Continuity.RnFieldHolderGap

/-!
# Joint Hölder moments away from the diagonal

On gap boxes, the joint Hölder seminorm has the improved time exponent of `prop:rncont`.
-/


public section
namespace GreensCDRP.Provider
open MeasureTheory
open scoped ENNReal
universe u

/-- On gap boxes, the joint Hölder seminorm has the improved time exponent of `prop:rncont`.
Source: `prop:rncont`. -/
theorem normalizedGreenField_holder_moment_le_of_pos_time_gap :
    ∀ p α γ η : ℝ, 70 < p → α ∈ Set.Ioo 0 (1 / 4 - 5 / p) →
      γ ∈ Set.Ioo 0 (1 / 2 - 5 / p) → η ∈ Set.Ioo 0 (1 - 5 / p) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
        ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
        ∀ T K B δ : ℝ, 1 ≤ T → 1 ≤ K → 1 ≤ B → δ ∈ Set.Ioo 0 1 →
          (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B)
            (fun q => Z ω (⟨q.1.1, le_of_lt
              (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))) ^ p ∂P) ≤
            ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) *
              K ^ p * δ ^ (-3 * p / 2)) := by
  exact GreensCDRP.isRnField_holder_gap_moment_le

end GreensCDRP.Provider
end
