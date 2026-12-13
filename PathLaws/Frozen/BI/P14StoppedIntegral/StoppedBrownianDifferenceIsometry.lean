-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Stopped

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem stopped_brownian_difference_isometry
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P}
    {i j : ι} (hij : i ≠ j) {f : elementaryIntegralDomain ℱ T P}
    {I J : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hJ : IsContinuousBrownianIntegral hB j f J)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).1 : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).1 : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) :
    MemLp (fun ω => (I (τ ω) ω - I (σ ω) ω) -
      (J (τ ω) ω - J (σ ω) ω)) 2 P ∧
      Integrable (fun ω => ((I (τ ω) ω - I (σ ω) ω) -
        (J (τ ω) ω - J (σ ω) ω)) ^ 2) P ∧
      Integrable (fun z =>
        (stoppedIntervalIntegrand (fun v ω => f.1 (v, ω))
          σ τ z.1 z.2) ^ 2) (timeProbabilityMeasure T P) ∧
      (∫ ω, ((I (τ ω) ω - I (σ ω) ω) -
        (J (τ ω) ω - J (σ ω) ω)) ^ 2 ∂P) =
        2 * ∫ z,
          (stoppedIntervalIntegrand (fun v ω => f.1 (v, ω))
            σ τ z.1 z.2) ^ 2 ∂timeProbabilityMeasure T P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.stopped_brownian_difference_isometry_provider hij hI hJ σ τ hσ hτ hστ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
