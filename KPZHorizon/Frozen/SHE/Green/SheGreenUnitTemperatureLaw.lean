-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.Probability.IdentDistrib
public import GreensCDRP.Frozen.SHE.SheGreen
public import KPZHorizon.Frozen.SHE.Green.SheUnitTemperatureGreen
import KPZHorizon.Provider.SHE.Green.SheGreenUnitTemperatureLaw

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace KPZHorizon

theorem she_green_unit_temperature_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β) :
    IdentDistrib (fun ω => GreensCDRP.sheGreen (Z ω) β)
      (fun ω => sheUnitTemperatureGreen (Z ω) β hβ) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_green_unit_temperature_law_provider P W hW Z hZ β hβ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
