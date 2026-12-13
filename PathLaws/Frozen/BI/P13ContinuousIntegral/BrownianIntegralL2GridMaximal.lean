-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Continuous

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem brownianIntegralL2_grid_maximal
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (f : elementaryIntegralDomain ℱ T P) (u : Set.Iic T)
    (grid : Finset (Set.Iic T)) (hgrid : grid.Nonempty)
    (hbound : ∀ v ∈ grid, v ≤ u) :
    Integrable (fun ω =>
      grid.sup' hgrid (fun v => (brownianIntegralL2 hB i v f ω) ^ 2)) P ∧
      Integrable (fun ω => (brownianIntegralL2 hB i u f ω) ^ 2) P ∧
      (∫ ω, grid.sup' hgrid
        (fun v => (brownianIntegralL2 hB i v f ω) ^ 2) ∂P) ≤
        4 * ∫ ω, (brownianIntegralL2 hB i u f ω) ^ 2 ∂P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownianIntegralL2_grid_maximal_provider hB i f u grid hgrid hbound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
