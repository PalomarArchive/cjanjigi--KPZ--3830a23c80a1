-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.QuadraticSums

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem TimePartition.tendsto_sum_norm_mul_norm_of_boundedVariation
    {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {T : ℝ≥0} (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (f : Set.Iic T → E) (g : Set.Iic T → G)
    (hf : Continuous f) (hg : BoundedVariationOn g Set.univ) :
    Tendsto (fun n => ∑ k : Fin (p n).count,
      ‖f ((p n).point k.succ) - f ((p n).point k.castSucc)‖ *
        ‖g ((p n).point k.succ) - g ((p n).point k.castSucc)‖)
      atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.TimePartition.tendsto_sum_norm_mul_norm_of_boundedVariation_provider p hmesh f g hf hg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
