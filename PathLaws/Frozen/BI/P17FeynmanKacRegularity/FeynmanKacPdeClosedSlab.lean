-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacRegularity.ClosedSlab

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_pde_closed_slab {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) :
    (∀ q : ℝ≥0, q ≤ T → ∀ x, 0 < feynmanKac μ D q x ∧ feynmanKac μ D q x ≠ ∞) ∧
    ∃ H : ℝ → EuclideanSpace ℝ ι → ℝ,
      (∀ q : ℝ≥0, q ≤ T → ∀ x, H q x = (feynmanKac μ D q x).toReal) ∧
      IsC12OnClosedSlab T H (fun q x =>
        (1 / 2 : ℝ) * Laplacian.laplacian (H q) x + D.potential x * H q x) ∧
      (∀ x, H 0 x = Real.exp (D.terminalLog x)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_pde_closed_slab_provider μ ℱ T hT D hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
