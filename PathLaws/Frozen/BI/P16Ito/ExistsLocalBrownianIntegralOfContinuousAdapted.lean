-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ItoLocal

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem exists_localBrownianIntegral_of_continuous_adapted
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (H : Set.Iic T → Ω → ℝ)
    (hHadapted : ∀ u : Set.Iic T, Measurable[ℱ u.1] (H u))
    (hHcontinuous : ∀ᵐ ω ∂P, Continuous (fun u => H u ω)) :
    ∃ I, IsLocalBrownianIntegral hB i H I :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.exists_localBrownianIntegral_of_continuous_adapted_provider hB i H hHadapted hHcontinuous
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
