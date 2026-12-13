-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StochLE
import GreensCDRP.KMG.Provider.StochasticMonotonicity

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

theorem polymer_stochastic_monotonicity_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t : ℝ) (h : s < t) (β x₁ x₂ : ℝ), x₁ < x₂ →
      ∀ y₁ y₂ : ℝ, y₁ < y₂ → ∀ (μ ζ : ↥icm)
        (F₁ F₂ B₁ B₂ : PathLaw s t),
        (∃ Q, IsM2MPolymer (Z ω) β s t h (Measure.dirac y₁) ζ.1 Q F₁) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h (Measure.dirac y₂) ζ.1 Q F₂) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h μ.1 (Measure.dirac x₁) Q B₁) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h μ.1 (Measure.dirac x₂) Q B₂) →
        StochLE F₁.toMeasure F₂.toMeasure ∧ StochLE B₁.toMeasure B₂.toMeasure :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.polymer_stochastic_monotonicity_ae Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
