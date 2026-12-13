-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.KM.GreenConcentration
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.Topology.Order.Basic
import KPZErgodicity.Main.Provider.Green.NormalizedGreenRateEqNegOneDivTwentyFour

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace KPZErgodicity

/-- The normalized Green mean has rate minus one twenty-fourth, both as its
supremum and as its limit through positive real durations. Source: `women`,
`lm:Z-grid`, `thm:Z-cont`; lane B calibration, repairs 3–5. -/
theorem normalized_green_rate_eq_neg_one_div_twenty_four
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d)) ∧
      IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) (-(1 : ℝ) / 24) ∧
      Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
        (Filter.comap Subtype.val atTop) (𝓝 (-(1 : ℝ) / 24)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.normalized_green_rate_eq_neg_one_div_twenty_four_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
