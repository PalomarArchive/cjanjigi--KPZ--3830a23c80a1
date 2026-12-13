module

public import KPZHorizon.SHE.GreenLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- The continuous Green-field law of H, `thm:Zinvar` and `Zeq`. -/
theorem she_green_unit_temperature_law_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β) :
    IdentDistrib (fun ω => GreensCDRP.sheGreen (Z ω) β)
      (fun ω => sheUnitTemperatureGreen (Z ω) β hβ) P P :=
by
  exact GreenLaw.unit_temperature_law P W hW Z hZ β hβ

end KPZHorizon

end
