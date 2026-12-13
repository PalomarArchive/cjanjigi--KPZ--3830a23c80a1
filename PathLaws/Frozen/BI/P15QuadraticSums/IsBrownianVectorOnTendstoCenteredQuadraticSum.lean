-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.QuadraticSums

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsBrownianVectorOn.tendsto_centeredQuadraticSum
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (H : ℕ → Set.Iic T → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hH : ∀ n, (p n).HasBoundedLeftMeasurableWeights ℱ P (H n) C)
    (i j : ι) :
    (∀ n, Integrable
      (fun ω => ((p n).centeredQuadraticSum B a (H n) i j ω) ^ 2) P) ∧
      Tendsto (fun n => ∫ ω,
        ((p n).centeredQuadraticSum B a (H n) i j ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n => (p n).centeredQuadraticSum B a (H n) i j)
        atTop (fun _ => 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.tendsto_centeredQuadraticSum_provider hB p hmesh H C hC hH i j
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
