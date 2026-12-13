module

public import KPZHorizon.SHE.GreenLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- The Green-field moment formula of H, `SHEchaos` and `thm:Zinvar` (KH-E30). -/
theorem she_green_first_moment_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β)
    (s x t y : ℝ) (hst : s < t) :
    Integrable (fun ω => GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩) P ∧
      (∫ ω, GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩ ∂P) =
        GreensCDRP.heat (t - s) (y - x) :=
by
  exact GreenLaw.first_moment P W hW Z hZ β hβ s x t y hst

end KPZHorizon

end
