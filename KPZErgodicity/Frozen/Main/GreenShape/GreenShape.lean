-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive
public import KPZErgodicity.Frozen.Main.GreenShape.GreenExpandingBoxError
public import KPZErgodicity.Main.Provider.GreenShape.GreenShape

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

theorem green_shape
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ C : ℝ, 0 < C →
      Tendsto (greenExpandingBoxError ⟨Z ω, hz⟩ C) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.green_shape_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
