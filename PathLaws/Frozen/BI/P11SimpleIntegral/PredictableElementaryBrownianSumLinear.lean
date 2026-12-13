-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Simple

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem PredictableElementary.brownianSum_linear
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (H K L : PredictableElementary ℱ T P)
    (hB : IsBrownianVectorOn ℱ a T B P) (c d : ℝ)
    (hL : ∀ᵐ z ∂timeProbabilityMeasure T P,
      L.process z.1 z.2 = c * H.process z.1 z.2 + d * K.process z.1 z.2)
    (i : ι) (u : Set.Iic T) :
    L.brownianSum B i u =ᵐ[P]
      fun ω => c * H.brownianSum B i u ω + d * K.brownianSum B i u ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.PredictableElementary.brownianSum_linear_provider H K L hB c d hL i u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
