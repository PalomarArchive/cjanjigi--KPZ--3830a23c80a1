-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.SHE.SheGreen
import KPZHorizon.Provider.SHE.Green.SheGreenSecondMomentLe

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace KPZHorizon

theorem she_green_second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β)
    (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s x t y : ℝ) (hst : s < t), t - s ≤ T₀ →
      Integrable (fun ω => GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩ ^ 2) P ∧
      (∫ ω, GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩ ^ 2 ∂P) ≤
        C * GreensCDRP.heat (t - s) (y - x) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_green_second_moment_le_provider P W hW Z hZ β hβ T₀ hT₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
