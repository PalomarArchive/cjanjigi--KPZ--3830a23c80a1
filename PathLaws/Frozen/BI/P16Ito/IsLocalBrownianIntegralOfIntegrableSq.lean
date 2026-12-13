-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ItoLocal

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsLocalBrownianIntegral.of_integrable_sq
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {H I : Set.Iic T → Ω → ℝ}
    (hI : IsLocalBrownianIntegral hB i H I)
    (hHadapted : ∀ u : Set.Iic T, Measurable[ℱ u.1] (H u))
    (hHcontinuous : ∀ᵐ ω ∂P, Continuous (fun u => H u ω))
    (hHsq : Integrable (fun z : ℝ≥0 × Ω =>
      if hz : z.1 ≤ T then (H ⟨z.1, hz⟩ z.2) ^ 2 else 0)
        (timeProbabilityMeasure T P)) :
    ∃ f : elementaryIntegralDomain ℱ T P,
      (∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
        f.1 z = H ⟨z.1, hz⟩ z.2) ∧
      IsContinuousBrownianIntegral hB i f I ∧
      ∀ u : Set.Iic T, MemLp (I u) 2 P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsLocalBrownianIntegral.of_integrable_sq_provider hI hHadapted hHcontinuous hHsq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
