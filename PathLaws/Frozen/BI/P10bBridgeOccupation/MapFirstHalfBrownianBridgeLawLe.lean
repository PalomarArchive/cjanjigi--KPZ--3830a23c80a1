-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.BridgeOccupation

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem map_first_half_brownianBridgeLaw_le
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun v w => w v) (W : Measure C(ℝ≥0, ℝ)))
    (v T : ℝ≥0) (hv : 0 < v) (hT : (0 : ℝ) < (T : ℝ)) :
    (brownianBridgeLaw hT 0 0 (scaledPathLaw v W) :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map
        (prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le))) ≤
    ENNReal.ofReal (Real.sqrt 2) •
      ((scaledPathLaw v W : Measure C(ℝ≥0, ℝ)).map
        (brownianSegment (T / 2) 0)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.map_first_half_brownianBridgeLaw_le_provider W hW v T hv hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
