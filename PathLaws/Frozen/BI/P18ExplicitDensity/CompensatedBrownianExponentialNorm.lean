-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ExplicitDensity

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem compensatedBrownianExponential_norm
    {Ω ι : Type*} [Fintype ι] {T : ℝ≥0}
    (X : Iic T → Ω → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι)
    (u : Iic T) (ω : Ω) :
    ‖compensatedBrownianExponential X θ u ω‖ =
        Real.exp (‖θ‖ ^ 2 * (u.1 : ℝ) / 2) ∧
      ‖compensatedBrownianExponential X θ u ω‖ ≤
        Real.exp (‖θ‖ ^ 2 * (T : ℝ) / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.compensatedBrownianExponential_norm_provider X θ u ω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
