-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Chaos.Provider.RnFieldAeEq

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem isNormalizedGreenField_ae_eq_of_same_noise :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z₁ Z₂ : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z₁ → IsNormalizedGreenField P W Z₂ →
      ∀ᵐ ω ∂P, Z₁ ω = Z₂ ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
