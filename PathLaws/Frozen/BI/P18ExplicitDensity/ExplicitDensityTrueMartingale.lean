-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ExplicitDensityAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem explicitDensity_true_martingale
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (L : Iic T → Ω → ℝ)
    (hLmeas : ∀ u, Measurable[ℱ u.1] (L u))
    (hLpos : ∀ᵐ ω ∂P, ∀ u : Iic T, 0 < L u ω)
    (f : ι → elementaryIntegralDomain ℱ T P)
    (I : ι → Iic T → Ω → ℝ)
    (hI : ∀ i, IsContinuousBrownianIntegral hB i (f i) (I i))
    (hLint : ∀ᵐ ω ∂P, ∀ u : Iic T, L u ω = 1 + ∑ i, I i u ω) :
    Martingale L (finiteHorizonFiltration ℱ T) P ∧
      (∀ᵐ ω ∂P, Continuous (fun u : Iic T => L u ω)) ∧
      (∀ u : Iic T, MemLp (L u) 2 P ∧ Integrable (L u) P ∧
        (∫ ω, L u ω ∂P) = 1 ∧
        P[L ⟨T, le_rfl⟩ | ℱ u.1] =ᵐ[P] L u) ∧
      IsProbabilityMeasure
        (P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω))) ∧
      P ≪ P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω)) ∧
      P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω)) ≪ P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.explicitDensity_true_martingale_provider hB L hLmeas hLpos f I hI hLint
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
