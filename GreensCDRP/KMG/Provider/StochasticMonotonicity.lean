module

public import GreensCDRP.KarlinMcGregor.StochasticOrderGrid
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StochLE
public import PathLaws.Measure.IncreasingPathTests

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory Set
open scoped ENNReal

universe u

/-- Both endpoint stochastic orders in `prop:stochmon`, `eq:stochmon:1`,
hold on one common event for all parameters. -/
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
        StochLE F₁.toMeasure F₂.toMeasure ∧ StochLE B₁.toMeasure B₂.toMeasure := by
  -- Retain the common environment event for both endpoint directions.
  filter_upwards [polymer_stochastic_order_grid_ae Ω P W hW Z hZ] with ω hgrid
  intro s t h β x₁ x₂ hx y₁ y₂ hy μ ζ F₁ F₂ B₁ B₂ hF₁ hF₂ hB₁ hB₂
  obtain ⟨hforward, hbackward⟩ := hgrid s t h β
  -- Interpolation promotes both grid comparisons to the frozen path tests.
  exact ⟨⟨inferInstance, inferInstance,
    PathLaws.integral_increasing_path_test_le_of_grids h F₁ F₂
      (hforward ζ y₁ y₂ hy F₁ F₂ hF₁ hF₂)⟩,
    ⟨inferInstance, inferInstance,
    PathLaws.integral_increasing_path_test_le_of_grids h B₁ B₂
      (hbackward μ x₁ x₂ hx B₁ B₂ hB₁ hB₂)⟩⟩

end GreensCDRP.Provider
