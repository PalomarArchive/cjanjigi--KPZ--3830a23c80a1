-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import PathLaws.Frozen.Assumptions.PathCentering
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
import PathLaws.Brownian.Provider.CenteredBridgeLaw

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem map_centeredPath_brownianBridgeLaw :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ {s t : ℝ} (h : s < t) (y x : ℝ),
        (brownianBridgeLaw h y x W).map (centeredPath h) =
          brownianBridgeLaw h 0 0 W :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PathLaws.map_centeredPath_brownianBridgeLaw_provider
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
