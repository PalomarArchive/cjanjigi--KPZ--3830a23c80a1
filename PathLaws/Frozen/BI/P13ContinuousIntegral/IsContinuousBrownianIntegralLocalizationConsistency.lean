-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Continuous

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsContinuousBrownianIntegral.localization_consistency
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f g : elementaryIntegralDomain ℱ T P} {I J : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hJ : IsContinuousBrownianIntegral hB i g J)
    (τ : Ω → Set.Iic T)
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).1 : WithTop ℝ≥0)))
    (hfg : ∀ᵐ z ∂timeProbabilityMeasure T P,
      z.1 ≤ (τ z.2).1 → f.1 z = g.1 z) :
    ∀ᵐ ω ∂P, ∀ u : Set.Iic T, u ≤ τ ω → I u ω = J u ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsContinuousBrownianIntegral.localization_consistency_provider hI hJ τ hτ hfg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
