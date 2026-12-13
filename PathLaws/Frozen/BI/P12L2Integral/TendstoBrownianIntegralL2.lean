-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.L2

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem tendsto_brownianIntegralL2
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (f : ℕ → elementaryIntegralDomain ℱ T P)
    (g : elementaryIntegralDomain ℱ T P) (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => brownianIntegralL2 hB i u (f n)) atTop
      (𝓝 (brownianIntegralL2 hB i u g)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.tendsto_brownianIntegralL2_provider hB i u f g hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
