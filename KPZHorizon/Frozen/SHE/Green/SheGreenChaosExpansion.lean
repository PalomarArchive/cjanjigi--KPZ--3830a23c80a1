-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.SHE.SheGreen
import KPZHorizon.Provider.SHE.Green.SheGreenChaosExpansion

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace KPZHorizon

theorem she_green_chaos_expansion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      (∀ k : ℕ, GreensCDRP.IsMultipleWienerIntegral P W k (I k)) ∧
      ∀ β : ℝ, 0 < β → ∀ (s x t y : ℝ) (hst : s < t),
        ∃ V : Lp ℝ 2 P,
          GreensCDRP.HasChaosSeriesSum P I β (fun k q => GreensCDRP.rhoK k s x t y q) V ∧
          (fun ω => GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩) =ᵐ[P]
            (fun ω => GreensCDRP.heat (t - s) (y - x) + V ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_green_chaos_expansion_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
