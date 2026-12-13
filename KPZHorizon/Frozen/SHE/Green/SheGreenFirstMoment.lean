-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.SHE.SheGreen
import KPZHorizon.Provider.SHE.Green.SheGreenFirstMoment

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace KPZHorizon

theorem she_green_first_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β)
    (s x t y : ℝ) (hst : s < t) :
    Integrable (fun ω => GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩) P ∧
      (∫ ω, GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩ ∂P) =
        GreensCDRP.heat (t - s) (y - x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_green_first_moment_provider P W hW Z hZ β hβ s x t y hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
