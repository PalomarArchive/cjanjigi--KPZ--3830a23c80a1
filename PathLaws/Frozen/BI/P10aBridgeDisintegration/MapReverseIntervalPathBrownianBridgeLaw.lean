-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.BridgeDisintegration

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem map_reverseIntervalPath_brownianBridgeLaw
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (v T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) (x y : ℝ) :
    (brownianBridgeLaw hT x y
      (scaledPathLaw v W) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map
        (reverseIntervalPath 0 (T : ℝ)) =
    (brownianBridgeLaw hT y x
      (scaledPathLaw v W) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.map_reverseIntervalPath_brownianBridgeLaw_provider W hW v T hT x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
