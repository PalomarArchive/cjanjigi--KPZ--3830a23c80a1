-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ItoLocal

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsLocalBrownianIntegral.indistinguishable
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {H I J : Set.Iic T → Ω → ℝ}
    (hI : IsLocalBrownianIntegral hB i H I)
    (hJ : IsLocalBrownianIntegral hB i H J) :
    ∀ᵐ ω ∂P, ∀ u : Set.Iic T, I u ω = J u ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsLocalBrownianIntegral.indistinguishable_provider hI hJ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
