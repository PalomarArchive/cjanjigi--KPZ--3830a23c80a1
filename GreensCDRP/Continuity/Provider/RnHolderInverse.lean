module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.Continuity.RnFieldHolderInverse

/-!
# Reciprocal Hölder moments

The reciprocal field satisfies the Hölder moment estimate of `prop:rncont:invHolder`, with the
stated raised moment order and horizon.
-/


public section
namespace GreensCDRP.Provider
open MeasureTheory
open scoped ENNReal
universe u

/-- The reciprocal field satisfies the Hölder moment estimate of `prop:rncont:invHolder`, with
the stated raised moment order and horizon. Source: `prop:rncont:invHolder`. -/
theorem normalizedGreenField_inv_holder_moment_le_of_raised_order :
    ∀ p α γ η θ₁ θ₂ : ℝ, 70 < p → α ∈ Set.Ioo 0 (1 / 14 - 5 / p) →
      γ ∈ Set.Ioo 0 (1 / 2 - 5 / p) → η ∈ Set.Ioo 0 (1 - 5 / p) →
      θ₁ ∈ Set.Ioo 0 1 → θ₂ ∈ Set.Ioo 0 1 → θ₁ + 2 * θ₂ = 1 →
      ∀ q : ℝ, (33 / 5 : ℝ) * p ≤ q → ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
        ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
        ∀ T K B : ℝ, 1 ≤ T → 1 ≤ K → 1 ≤ B →
          let a := -2 * q / θ₂
          let w : ℝ → ℝ≥0∞ := fun z =>
            if a = 0 then 1 else if a < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ a
          let D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
            ∫⁻ ω, w (Z ω (⟨(0, 0, r, 0), hr.1⟩, B)) ∂P
          (∫⁻ ω, (endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
            (fun u => (Z ω (⟨u.1.1, u.2.1.1⟩, u.1.2))⁻¹)) ^ p ∂P) ≤
            ENNReal.ofReal (C * Real.exp
              (C * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * K ^ p) *
                D ^ (2 * θ₂ * p / q) := by
  exact GreensCDRP.isRnField_inv_holder_moment_le

end GreensCDRP.Provider
end
