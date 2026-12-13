-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.L2

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem brownianIntegralL2_elementary
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (H : PredictableElementary ℱ T P)
    (f : elementaryIntegralDomain ℱ T P)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, f.1 z = H.process z.1 z.2) :
    (brownianIntegralL2 hB i u f : Ω → ℝ) =ᵐ[P]
      H.brownianSum B i u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownianIntegralL2_elementary_provider hB i u H f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
