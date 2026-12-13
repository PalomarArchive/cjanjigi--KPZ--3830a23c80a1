module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.RnGrowth
import GreensCDRP.Continuity.RnPolynomialFromGrowth

open MeasureTheory Filter

public section
namespace GreensCDRP
universe u

theorem isRnField_poly_bounds_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 < C ∧
        ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
          β ∈ Set.Icc (-B) B →
          C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ Z ω (⟨(s, y, t, x), h⟩, β) ∧
            Z ω (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
  intro Ω _ P _ W hW Z hZ
  filter_upwards [isRnField_growth_ae Ω P W hW Z hZ] with ω hω
  intro T B hT hB
  obtain ⟨h1, h2, -⟩ := hω T B hT hB
  exact exists_poly_bounds_of_box_growth (Z ω) T B h1 h2

end GreensCDRP
end
