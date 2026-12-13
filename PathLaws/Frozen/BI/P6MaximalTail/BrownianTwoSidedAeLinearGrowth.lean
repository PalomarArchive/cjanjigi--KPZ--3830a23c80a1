-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.MaximalTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws

theorem brownian_two_sided_ae_linear_growth {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ι → Ω → C(ℝ, ℝ))
    (hpos : ∀ i,
      IsBrownianReal (fun u ω => B i ω (u : ℝ)) μ)
    (hneg : ∀ i,
      IsBrownianReal (fun u ω => B i ω (-(u : ℝ))) μ) :
    ∀ᵐ ω ∂μ, ∀ a : ℝ, 0 < a →
      EventuallyTwoSidedLinearBound (fun i => B i ω) a ∧
      HasTwoSidedLinearEnvelope (fun i => B i ω) a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownian_two_sided_ae_linear_growth_provider μ B hpos hneg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
