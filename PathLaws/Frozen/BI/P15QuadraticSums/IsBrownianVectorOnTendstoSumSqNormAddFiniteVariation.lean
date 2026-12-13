-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.QuadraticSums

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsBrownianVectorOn.tendsto_sum_sq_norm_add_finiteVariation
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P) :
    TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      ‖(B ((p n).point k.succ) ω + A ((p n).point k.succ) ω) -
        (B ((p n).point k.castSucc) ω + A ((p n).point k.castSucc) ω)‖ ^ 2)
      atTop (fun _ => (T : ℝ) * ∑ i, a i i) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.tendsto_sum_sq_norm_add_finiteVariation_provider hB p hmesh A hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
