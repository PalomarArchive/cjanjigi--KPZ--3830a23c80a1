module

public import KPZHorizon.SHE.GreenLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- The Green-field moment formula of H, `SHEchaos` and `thm:Zinvar` (KH-E30). -/
theorem she_green_second_moment_le_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β)
    (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s x t y : ℝ) (hst : s < t), t - s ≤ T₀ →
      Integrable (fun ω => GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩ ^ 2) P ∧
      (∫ ω, GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩ ^ 2 ∂P) ≤
        C * GreensCDRP.heat (t - s) (y - x) ^ 2 :=
by
  exact GreenLaw.second_moment_le P W hW Z hZ β hβ T₀ hT₀

end KPZHorizon

end
