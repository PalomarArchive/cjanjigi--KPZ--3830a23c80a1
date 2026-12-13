-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.Provider.RnHolder

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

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
            ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) * K ^ p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.normalizedGreenField_holder_moment_le
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END

