module

public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.GaussianAdapters.RnFieldIndistinguishability

/-!
# Indistinguishability of normalized fields

Continuous versions of the same normalized chaos series agree on one event of full probability
(`thm:rnreg`).
-/

public section
namespace GreensCDRP.Provider

open MeasureTheory

universe u

/-- Continuous versions of the same normalized chaos series agree on one event of full probability
(`thm:rnreg`). -/
theorem isNormalizedGreenField_ae_eq_of_same_noise :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z₁ Z₂ : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z₁ → IsNormalizedGreenField P W Z₂ →
      ∀ᵐ ω ∂P, Z₁ ω = Z₂ ω := by
  intro Ω _ P _ W _hW Z₁ Z₂ hZ₁ hZ₂
  exact GaussianAdapters.isRnField_indistinguishable P W Z₁ Z₂ hZ₁ hZ₂

end GreensCDRP.Provider
end
