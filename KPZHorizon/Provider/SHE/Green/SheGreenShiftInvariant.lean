module

public import KPZHorizon.SHE.GreenLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- The continuous Green-field law of H, `thm:Zinvar` and `Zeq`. -/
theorem she_green_shift_invariant_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β) (u a : ℝ) :
    IdentDistrib (fun ω => GreensCDRP.sheGreen (Z ω) β)
      (fun ω => sheShiftedGreen (Z ω) β u a) P P :=
by
  exact GreenLaw.shift_law P W hW Z hZ β hβ u a

end KPZHorizon

end
