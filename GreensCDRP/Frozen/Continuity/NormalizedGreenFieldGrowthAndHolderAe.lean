-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.TimeSpaceGapBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.Provider.RnGrowth

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter
open scoped ENNReal Topology

universe u

theorem normalizedGreenField_growth_and_holder_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      let w : ℝ → ℝ≥0∞ := fun z => if z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ (-1 : ℝ)
      ∀ᵐ ω ∂P, ∀ T B : ℝ, 0 < T → 0 < B →
        Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
          (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
            ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)|)) atTop (𝓝 0) ∧
        Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
          (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
            w (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)))) atTop (𝓝 0) ∧
        ∀ α γ η : ℝ, α ∈ Set.Ioo 0 (1 / 4) → γ ∈ Set.Ioo 0 (1 / 2) →
          η ∈ Set.Ioo 0 1 →
          Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-7 : ℝ)) *
            endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K (1 / K) ×ˢ Set.Icc (-B) B)
              (fun q => Z ω (⟨q.1.1, le_of_lt
                (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2)))
                  atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.normalizedGreenField_growth_and_holder_ae
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END

