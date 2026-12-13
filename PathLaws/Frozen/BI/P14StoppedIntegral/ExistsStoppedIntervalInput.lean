-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Stopped

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem exists_stoppedIntervalInput
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (f : elementaryIntegralDomain ℱ T P)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).1 : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).1 : WithTop ℝ≥0))) :
    ∃ g : elementaryIntegralDomain ℱ T P,
      ∀ᵐ z ∂timeProbabilityMeasure T P,
        g.1 z = stoppedIntervalIntegrand (fun v ω => f.1 (v, ω))
          σ τ z.1 z.2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.exists_stoppedIntervalInput_provider f σ τ hσ hτ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
