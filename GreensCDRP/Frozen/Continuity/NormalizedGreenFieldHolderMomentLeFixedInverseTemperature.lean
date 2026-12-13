-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.EndpointHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.Provider.RnHolderFixed

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

theorem normalizedGreenField_holder_moment_le_fixed_inverse_temperature :
    ∀ p α γ : ℝ, 56 < p → α ∈ Set.Ioo 0 (1 / 14 - 4 / p) →
      γ ∈ Set.Ioo 0 (1 / 2 - 4 / p) →
      ∀ q : ℝ, (33 / 5 : ℝ) * p ≤ q → ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
        ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
        ∀ β T K : ℝ, 1 ≤ T → 1 ≤ K →
          let D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
            ∫⁻ ω, ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, β)| ^ q ∂P
          (∫⁻ ω, (endpointHolderSeminorm α γ (timeSpaceBox T K)
            (fun a => Z ω (⟨a.1, a.2.1⟩, β))) ^ p ∂P) ≤
            ENNReal.ofReal (C * |β| ^ p * T ^ (2 * p) * K ^ p) * D ^ (p / q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.normalizedGreenField_holder_moment_le_fixed_inverse_temperature
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END

