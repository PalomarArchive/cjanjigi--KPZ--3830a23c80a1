-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.SimpleAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem PredictableElementary.measurable_brownianSum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (H : PredictableElementary ℱ T P) (hB : IsBrownianVectorOn ℱ a T B P)
    (i : ι) (u : Set.Iic T) :
    Measurable[ℱ u.1] (H.brownianSum B i u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.PredictableElementary.measurable_brownianSum_provider H hB i u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
