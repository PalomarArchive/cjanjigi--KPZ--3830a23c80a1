-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.SimpleAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem PredictableElementary.condExp_brownianSum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (H : PredictableElementary ℱ T P) (hB : IsBrownianVectorOn ℱ a T B P)
    (i : ι) (s t : Set.Iic T) (hst : s ≤ t) :
    Integrable (H.brownianSum B i t) P ∧
      P[H.brownianSum B i t | ℱ s.1] =ᵐ[P] H.brownianSum B i s :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.PredictableElementary.condExp_brownianSum_provider H hB i s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
