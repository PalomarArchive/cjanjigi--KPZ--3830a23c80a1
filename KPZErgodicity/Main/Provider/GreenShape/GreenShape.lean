module

public import KPZErgodicity.Main.Shape.GreenSharpShapeAssembly
public import KPZErgodicity.Main.Shape.GreenExteriorProbabilityBound
public import KPZErgodicity.Main.Shape.CghCenteredBridgeEvents
public import KPZErgodicity.Main.Shape.CghConditionalDomination

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace KPZErgodicity

/-- The expanding-box Green error tends to zero almost surely for every
positive scale. Source: manuscript `aux0001` with KE38, and `thm:Z-cont`. -/
theorem green_shape_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ C : ℝ, 0 < C →
      Tendsto (greenExpandingBoxError ⟨Z ω, hz⟩ C) atTop (𝓝 0) := by
  -- The accepted continuum comparison supplies the reference tail at every radius.
  have htail := green_reference_tail_of_cgh_continuum_domination P W hW Z hZ
    (cgh_first_curve_dominates_free_bridge P W hW Z hZ)
  -- Assemble the reference tail with the upper transfer and its exterior bound.
  refine green_shape_of_reference_tail_and_upper P W hW Z hZ htail ?_
  apply green_shape_upper_transfer_of_exterior_ae P W hW Z hZ
  exact (green_exterior_probability_bound_ae P W hW Z hZ).mono fun _ hω _ _ => hω

end KPZErgodicity

end
