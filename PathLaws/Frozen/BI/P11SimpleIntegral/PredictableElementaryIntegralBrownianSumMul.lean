-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Simple

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem PredictableElementary.integral_brownianSum_mul
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (H K : PredictableElementary ℱ T P)
    (hB : IsBrownianVectorOn ℱ a T B P) (i j : ι) (u : Set.Iic T) :
    Integrable (fun ω => H.brownianSum B i u ω * K.brownianSum B j u ω) P ∧
      Integrable (fun z => H.process z.1 z.2 * K.process z.1 z.2)
        (timeProbabilityMeasure u.1 P) ∧
      (∫ ω, H.brownianSum B i u ω * K.brownianSum B j u ω ∂P) =
        a i j * ∫ z, H.process z.1 z.2 * K.process z.1 z.2
          ∂timeProbabilityMeasure u.1 P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.PredictableElementary.integral_brownianSum_mul_provider H K hB i j u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
