-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.L2

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem brownianIntegralL2_linear
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (c d : ℝ) (f g : elementaryIntegralDomain ℱ T P) :
    brownianIntegralL2 hB i u (c • f + d • g) =
      c • brownianIntegralL2 hB i u f +
        d • brownianIntegralL2 hB i u g :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownianIntegralL2_linear_provider hB i u c d f g
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
