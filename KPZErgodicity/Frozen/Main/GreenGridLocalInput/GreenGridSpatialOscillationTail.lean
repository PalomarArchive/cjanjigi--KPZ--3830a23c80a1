-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive
public import KPZErgodicity.Frozen.Main.GreenGridLocalInput.GreenGridSpatialOscillation
public import KPZErgodicity.Main.Provider.GreenGridLocalInput.GreenGridSpatialOscillationTail

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

theorem green_grid_spatial_oscillation_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ dStar uStar A c : ℝ,
      0 < dStar ∧ 0 < uStar ∧ 0 < A ∧ 0 < c ∧
        ∀ (d : Set.Ioi (0 : ℝ)) (u : ℝ), dStar ≤ (d : ℝ) → uStar ≤ u →
          P {ω | ∃ hz : green_positive (Z ω), u ≤ greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-c * u)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
