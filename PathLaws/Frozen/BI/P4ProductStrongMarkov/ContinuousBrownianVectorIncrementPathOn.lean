-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.ProductStrongMarkov

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace PathLaws

theorem continuous_brownianVectorIncrementPathOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℝ≥0) (w : ι → C(ℝ≥0, ℝ)) :
    Continuous (fun r => brownianVectorIncrementPathOn L r w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.continuous_brownianVectorIncrementPathOn_provider L w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
