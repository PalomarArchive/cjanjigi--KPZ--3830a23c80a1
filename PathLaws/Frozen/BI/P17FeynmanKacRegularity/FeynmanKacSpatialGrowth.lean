-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacRegularity.SpatialGrowth

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_spatial_growth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ≥0, q ≤ T → ∀ x : EuclideanSpace ℝ ι,
      feynmanKac μ D q x ≠ ∞ ∧
      |(feynmanKac μ D q x).toReal| +
        ‖fderiv ℝ (fun y => (feynmanKac μ D q y).toReal) x‖ +
        ‖fderiv ℝ (fderiv ℝ (fun y => (feynmanKac μ D q y).toReal)) x‖ ≤
        C * Real.exp (D.growthRate * ∑ i, |x i|) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_spatial_growth_provider μ ℱ T D hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
