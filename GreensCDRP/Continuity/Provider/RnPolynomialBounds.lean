module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.Continuity.RnPolynomialBounds

/-!
# Polynomial bounds for the normalized field

On bounded time and temperature windows the field has simultaneous upper and reciprocal lower
polynomial bounds (`cor:growth`).
-/


public section
namespace GreensCDRP.Provider
open MeasureTheory Filter
open scoped ENNReal Topology
universe u

/-- On bounded time and temperature windows the field has simultaneous upper and reciprocal
lower polynomial bounds (`cor:growth`). -/
theorem normalizedGreenField_quartic_bounds_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 < C ∧
        ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
          β ∈ Set.Icc (-B) B →
          C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ Z ω (⟨(s, y, t, x), h⟩, β) ∧
            Z ω (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) :=
  by exact GreensCDRP.isRnField_poly_bounds_ae

end GreensCDRP.Provider
end
