-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.L2

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem brownianIntegralL2_difference_cross
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i j k l : ι)
    (s t : Set.Iic T) (f g : elementaryIntegralDomain ℱ T P) :
    Integrable (fun ω =>
      (brownianIntegralL2 hB i s f ω - brownianIntegralL2 hB j s f ω) *
      (brownianIntegralL2 hB k t g ω - brownianIntegralL2 hB l t g ω)) P ∧
      Integrable (fun z => f.1 z * g.1 z)
        (timeProbabilityMeasure (min s t).1 P) ∧
      (∫ ω,
        (brownianIntegralL2 hB i s f ω - brownianIntegralL2 hB j s f ω) *
        (brownianIntegralL2 hB k t g ω - brownianIntegralL2 hB l t g ω) ∂P) =
        (a i k - a i l - a j k + a j l) *
          ∫ z, f.1 z * g.1 z
            ∂timeProbabilityMeasure (min s t).1 P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownianIntegralL2_difference_cross_provider hB i j k l s t f g
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
