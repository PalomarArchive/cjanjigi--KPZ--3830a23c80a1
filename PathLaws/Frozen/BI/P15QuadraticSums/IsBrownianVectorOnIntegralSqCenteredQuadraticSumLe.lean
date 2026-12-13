-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.QuadraticSums

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsBrownianVectorOn.integral_sq_centeredQuadraticSum_le
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (p : TimePartition T)
    (H : Set.Iic T → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hH : p.HasBoundedLeftMeasurableWeights ℱ P H C)
    (i j : ι) :
    Integrable (p.centeredQuadraticSum B a H i j) P ∧
      Integrable (fun ω => (p.centeredQuadraticSum B a H i j ω) ^ 2) P ∧
      (∫ ω, p.centeredQuadraticSum B a H i j ω ∂P) = 0 ∧
      (∫ ω, (p.centeredQuadraticSum B a H i j ω) ^ 2 ∂P) ≤
        C ^ 2 * (a i i * a j j + (a i j) ^ 2) *
          ∑ k : Fin p.count,
            ((p.point k.succ).1 - (p.point k.castSucc).1 : ℝ) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.integral_sq_centeredQuadraticSum_le_provider hB p H C hC hH i j
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
