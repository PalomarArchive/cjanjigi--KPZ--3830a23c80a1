-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.Provider.RnPolynomialBounds

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem normalizedGreenField_quartic_bounds_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 < C ∧
        ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
          β ∈ Set.Icc (-B) B →
          C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ Z ω (⟨(s, y, t, x), h⟩, β) ∧
            Z ω (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.normalizedGreenField_quartic_bounds_ae
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END

