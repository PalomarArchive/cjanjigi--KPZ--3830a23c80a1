-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.MollifiedExpansion

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem exists_initialChaosAction
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P S.W n (I n)) :
    ∃ J : (n : ℕ) → initialChronologicalKernelSpace P S.B n →L[ℝ] Lp ℝ 2 P,
      IsInitialChaosAction P S.B I J ∧
      (∀ J', IsInitialChaosAction P S.B I J' → J' = J) ∧
      (∀ n (F G : initialChronologicalKernelSpace P S.B n),
        inner ℝ (J n F) (J n G) = inner ℝ F.1 G.1 ∧
        ‖J n F - J n G‖ = ‖F.1 - G.1‖) ∧
      (∀ n j, n ≠ j → ∀ (F : initialChronologicalKernelSpace P S.B n)
        (G : initialChronologicalKernelSpace P S.B j), inner ℝ (J n F) (J j G) = 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_initialChaosAction_provider P S I hI
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
