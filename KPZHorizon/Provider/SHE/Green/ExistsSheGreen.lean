module

public import KPZHorizon.SHE.GreenLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- The Green field construction of H, Section 3.1 and `SHEchaos`. -/
theorem exists_she_green_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) :
    ∃ Z : GreensCDRP.NormalizedGreenField Ω,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      ∀ᵐ ω ∂P, ∀ β : ℝ, 0 < β →
        ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples, 0 < GreensCDRP.sheGreen (Z ω) β p :=
by
  exact GreenLaw.exists_positive_green P W hW

end KPZHorizon

end
