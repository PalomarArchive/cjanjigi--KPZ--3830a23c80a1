-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Exponential.Wick

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace GaussianAnalysis

theorem integral_sq_projected_wick_mixtures_le {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hjoint : Measurable (fun z : H × Ω => W z.1 z.2))
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → H) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K] :
    let k_m : A → H := K.starProjection ∘ k
    ∃ (z z_m : Ω → ℝ) (M M_m : Ω → H),
      IsWickMixture P W ν k z ∧
      IsWickMixture P W ν k_m z_m ∧
      IsWickVectorMixture P W ν k M ∧
      IsWickVectorMixture P W ν k_m M_m ∧
      Integrable (fun ω => z ω ^ 2) P ∧
      Integrable (fun ω => z_m ω ^ 2) P ∧
      Integrable (fun ω => ‖M ω‖ ^ 2) P ∧
      Integrable (fun ω => ‖M_m ω‖ ^ 2) P ∧
      (∫ ω, z_m ω ^ 2 ∂P) ≤ (∫ ω, z ω ^ 2 ∂P) ∧
      (∫ ω, ‖M_m ω‖ ^ 2 ∂P) ≤ (∫ ω, ‖M ω‖ ^ 2 ∂P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integral_sq_projected_wick_mixtures_le_provider P W hW hjoint ν k hk R hR hbound K
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
