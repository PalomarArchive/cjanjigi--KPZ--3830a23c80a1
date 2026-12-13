-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Stopped

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsContinuousBrownianIntegral.stopped_interval
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).1 : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).1 : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) :
    ∃ (g : elementaryIntegralDomain ℱ T P) (J : Set.Iic T → Ω → ℝ),
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        g.1 z = stoppedIntervalIntegrand (fun v ω => f.1 (v, ω))
          σ τ z.1 z.2) ∧
      IsContinuousBrownianIntegral hB i g J ∧
      ∀ᵐ ω ∂P, ∀ u : Set.Iic T,
        J u ω = I (min u (τ ω)) ω - I (min u (σ ω)) ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsContinuousBrownianIntegral.stopped_interval_provider hI σ τ hσ hτ hστ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
