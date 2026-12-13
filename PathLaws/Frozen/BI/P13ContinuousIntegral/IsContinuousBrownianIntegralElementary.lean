-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Continuous

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsContinuousBrownianIntegral.elementary
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (H : PredictableElementary ℱ T P)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, f.1 z = H.process z.1 z.2) :
    ∀ᵐ ω ∂P, ∀ u : Set.Iic T, I u ω = H.brownianSum B i u ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsContinuousBrownianIntegral.elementary_provider hI H hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
