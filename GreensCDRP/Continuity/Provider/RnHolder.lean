module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.Continuity.RnFieldHolder

/-!
# Joint Hölder moments

The joint time, space, and temperature Hölder seminorm satisfies the moment estimate of
`prop:rncont:Holderb`.
-/


public section
namespace GreensCDRP.Provider
open MeasureTheory
open scoped ENNReal
universe u

/-- The joint time, space, and temperature Hölder seminorm satisfies the moment estimate of
`prop:rncont:Holderb`. Source: `prop:rncont:Holderb`. -/
theorem normalizedGreenField_holder_moment_le :
    ∀ p α γ η : ℝ, 70 < p → α ∈ Set.Ioo 0 (1 / 14 - 5 / p) →
      γ ∈ Set.Ioo 0 (1 / 2 - 5 / p) → η ∈ Set.Ioo 0 (1 - 5 / p) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
        ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
        ∀ T K B : ℝ, 1 ≤ T → 1 ≤ K → 1 ≤ B →
          (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
            (fun q => Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))) ^ p ∂P) ≤
            ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) * K ^ p) := by
  exact GreensCDRP.isRnField_holder_moment_le

end GreensCDRP.Provider
end
