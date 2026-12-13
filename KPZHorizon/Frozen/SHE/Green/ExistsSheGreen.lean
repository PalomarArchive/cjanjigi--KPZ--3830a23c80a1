-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.SHE.SheGreen
import KPZHorizon.Provider.SHE.Green.ExistsSheGreen

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace KPZHorizon

theorem exists_she_green {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) :
    ∃ Z : GreensCDRP.NormalizedGreenField Ω,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      ∀ᵐ ω ∂P, ∀ β : ℝ, 0 < β →
        ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples, 0 < GreensCDRP.sheGreen (Z ω) β p :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.exists_she_green_provider P W hW
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
