module

public import KPZErgodicity.Main.Green.GreenRateCalibrationFromGrid
public import KPZErgodicity.Main.Shape.CghCenteredBridgeEvents
public import KPZErgodicity.Main.Shape.CghConditionalDomination

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace KPZErgodicity

/-- The normalized Green mean has rate minus one twenty-fourth, both as its
supremum and as its limit through positive real durations. Source: `women`,
`lm:Z-grid`, `thm:Z-cont`; lane B calibration, repairs 3–5. -/
theorem normalized_green_rate_eq_neg_one_div_twenty_four_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d)) ∧
      IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) (-(1 : ℝ) / 24) ∧
      Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
        (Filter.comap Subtype.val atTop) (𝓝 (-(1 : ℝ) / 24)) := by
  -- The accepted continuum comparison gives the reference tail at unit radius.
  have htail := green_reference_tail_of_cgh_continuum_domination P W hW Z hZ
    (cgh_first_curve_dominates_free_bridge P W hW Z hZ)
  -- Calibrate the normalized mean using that tail at C = 1.
  exact normalized_green_rate_eq_neg_one_div_twenty_four_of_reference_tail
    P W hW Z hZ (htail 1 (by norm_num))

end KPZErgodicity

end
