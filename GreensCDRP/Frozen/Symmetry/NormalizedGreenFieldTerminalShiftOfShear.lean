-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Shear
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Symmetry.Provider.RnShearTranslation

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem normalizedGreenField_terminal_shift_of_shear :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (s t z : ℝ) (h : s < t) (θ : Ω → Ω), MeasurePreserving θ P P →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] shearFun s (z / (t - s)) (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ ω)) =ᵐ[P] W g) →
      ∀ᵐ ω ∂P, ∀ x y β : ℝ,
        Z (θ ω) (⟨(s, y, t, x + z), h.le⟩, β) =
          Z ω (⟨(s, y, t, x), h.le⟩, β) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.normalizedGreenField_terminal_shift_of_shear
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
