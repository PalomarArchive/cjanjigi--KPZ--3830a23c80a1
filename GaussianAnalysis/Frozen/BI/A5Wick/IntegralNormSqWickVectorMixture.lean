-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Exponential.Wick

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace GaussianAnalysis

theorem integral_norm_sq_wick_vector_mixture {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hjoint : Measurable (fun z : H × Ω => W z.1 z.2))
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → H) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R) :
    ∃ M : Ω → H,
      IsWickVectorMixture P W ν k M ∧
      Integrable M P ∧
      MemLp M 2 P ∧
      Integrable (fun ω => ‖M ω‖ ^ 2) P ∧
      Integrable (fun a : A × A => inner ℝ (k a.1) (k a.2) *
        Real.exp (inner ℝ (k a.1) (k a.2))) (ν.prod ν) ∧
      (∫ ω, ‖M ω‖ ^ 2 ∂P) =
        ∫ a : A × A, inner ℝ (k a.1) (k a.2) *
          Real.exp (inner ℝ (k a.1) (k a.2)) ∂(ν.prod ν) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integral_norm_sq_wick_vector_mixture_provider P W hW hjoint ν k hk R hR hbound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
