module

public import KPZErgodicity.Main.Shape.CghLimitConditionalOrder
public import KPZErgodicity.Main.Shape.CghFiniteOcyBridgeComparison
import PathLaws.Frozen.KM.OCYGibbs.OcyFirstCurveDominatesFreeBridge

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KPZErgodicity

/-- CGH `p.locreg`: the conditional top curve dominates the free endpoint bridge.
The height version is chosen before the interval and increasing path test. -/
theorem cgh_first_curve_dominates_free_bridge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : Set.Ioi (0 : ℝ)) (B : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun t w => w t) (B : Measure C(ℝ≥0, ℝ))) :
    ∃ H : Ω → C(ℝ, ℝ), Measurable H ∧
      (∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
        ∀ x : ℝ, H ω x = cghScaledHeight ⟨Z ω, hz⟩ d ⟨1, zero_lt_one⟩ x) ∧
      ∀ (a b : ℝ) (hab : a < b), ∀ᵐ ω ∂P,
        PathLaws.is_stochastically_dominated
          (PathLaws.brownianBridgeLaw hab (H ω a) (H ω b) B : Measure C(Set.Icc a b, ℝ))
          (conditionalCghTopLaw P H a b ω) := by
  -- The OCY provider supplies the finite comparisons needed by the continuum limit.
  exact cgh_first_curve_dominates_free_bridge_of_finite_ocy P W hW Z hZ d B hB
    (eventually_cgh_finite_ocy_bridge_comparison P d B hB
      PathLaws.Polymer.OCY.ocy_first_curve_dominates_free_bridge)

end KPZErgodicity

end
