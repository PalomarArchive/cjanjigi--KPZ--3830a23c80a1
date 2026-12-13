-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Invariance.Slope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem spatialTestL2_inner (f g : SpatialTestFunction) :
    Integrable (fun x => f.1 x * g.1 x) (volume : Measure ℝ) ∧
      inner ℝ (spatialTestL2 f) (spatialTestL2 g) =
        ∫ x, f.1 x * g.1 x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.spatialTestL2_inner_provider f g
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
