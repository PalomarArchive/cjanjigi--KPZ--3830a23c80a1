-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacRegularity.Basic

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_integrable_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ ι) :
    Integrable (feynmanKacWeight D q x) μ ∧
    (∀ p : ℝ, 0 < p → MemLp (feynmanKacWeight D q x) (ENNReal.ofReal p) μ) ∧
    0 < feynmanKac μ D q x ∧ feynmanKac μ D q x ≠ ∞ ∧
    (feynmanKac μ D q x).toReal = ∫ w, feynmanKacWeight D q x w ∂μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_integrable_pos_provider μ ℱ T D hB q hq x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
