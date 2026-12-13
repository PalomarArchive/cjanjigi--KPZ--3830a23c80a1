-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Stopped

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsContinuousBrownianIntegral.stopped_cross
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i j : ι}
    {f g : elementaryIntegralDomain ℱ T P}
    {I J : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hJ : IsContinuousBrownianIntegral hB j g J)
    (σ τ σ' τ' : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).1 : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).1 : WithTop ℝ≥0)))
    (hσ' : IsStoppingTime ℱ (fun ω => ((σ' ω).1 : WithTop ℝ≥0)))
    (hτ' : IsStoppingTime ℱ (fun ω => ((τ' ω).1 : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) (hστ' : ∀ ω, σ' ω ≤ τ' ω) :
    Integrable (fun ω =>
      (I (τ ω) ω - I (σ ω) ω) * (J (τ' ω) ω - J (σ' ω) ω)) P ∧
      Integrable (fun z =>
        stoppedIntervalIntegrand (fun v ω => f.1 (v, ω)) σ τ z.1 z.2 *
        stoppedIntervalIntegrand (fun v ω => g.1 (v, ω)) σ' τ' z.1 z.2)
        (timeProbabilityMeasure T P) ∧
      (∫ ω, (I (τ ω) ω - I (σ ω) ω) *
        (J (τ' ω) ω - J (σ' ω) ω) ∂P) =
        a i j * ∫ z,
          stoppedIntervalIntegrand (fun v ω => f.1 (v, ω)) σ τ z.1 z.2 *
          stoppedIntervalIntegrand (fun v ω => g.1 (v, ω)) σ' τ' z.1 z.2
          ∂timeProbabilityMeasure T P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsContinuousBrownianIntegral.stopped_cross_provider hI hJ σ τ σ' τ' hσ hτ hσ' hτ' hστ hστ'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
