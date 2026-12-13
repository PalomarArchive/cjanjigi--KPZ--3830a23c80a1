-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.QuadraticSums

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsBrownianVectorOn.tendsto_sum_abs_spatialTaylorRemainder
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (F : Set.Iic T → EuclideanSpace ℝ ι → ℝ)
    (hF : IsSpatialC2 F) :
    TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      let s := (p n).point k.castSucc
      let t := (p n).point k.succ
      let x := B s ω + A s ω
      let h := (B t ω + A t ω) - x
      |spatialTaylorRemainder ⟨F, hF⟩ s x h|)
      atTop (fun _ => 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.tendsto_sum_abs_spatialTaylorRemainder_provider hB p hmesh A hA F hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
