-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.TimeSpaceInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.InitialConditions.Provider.Holder

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

theorem superposition_holder_lt_top :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ μ ζ : Measure ℝ, μ ∈ icm → ζ ∈ icm →
        (∀ (s t x β : ℝ) (h : s < t),
          superposition (Z ω) β s t x h μ < ∞ ∧
          terminalSuperposition (Z ω) β s t x h ζ < ∞) ∧
        ∀ δ B K T : ℝ, 0 < δ → 0 < B → 0 < K → 0 < T →
        ∀ α γ η : ℝ, α ∈ Set.Ioo 0 (1 / 4) → γ ∈ Set.Ioo 0 (1 / 2) →
          η ∈ Set.Ioo 0 1 →
          let Γ := timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B
          timeSpaceInverseTemperatureHolderSeminorm α γ η Γ (fun p =>
            (superposition (Z ω) p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2
              p.2.1.1 μ).toReal) < ∞ ∧
          timeSpaceInverseTemperatureHolderSeminorm α γ η Γ (fun p =>
            (terminalSuperposition (Z ω) p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2
              p.2.1.1 ζ).toReal) < ∞ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.superposition_holder_lt_top
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
