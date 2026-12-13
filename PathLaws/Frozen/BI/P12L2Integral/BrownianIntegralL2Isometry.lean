-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.L2

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem brownianIntegralL2_isometry
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (f : elementaryIntegralDomain ℱ T P) :
    Integrable (fun ω => (brownianIntegralL2 hB i u f ω) ^ 2) P ∧
      Integrable (fun z => (f.1 z) ^ 2) (timeProbabilityMeasure u.1 P) ∧
      (∫ ω, (brownianIntegralL2 hB i u f ω) ^ 2 ∂P) =
        a i i * ∫ z, (f.1 z) ^ 2 ∂timeProbabilityMeasure u.1 P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownianIntegralL2_isometry_provider hB i u f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
