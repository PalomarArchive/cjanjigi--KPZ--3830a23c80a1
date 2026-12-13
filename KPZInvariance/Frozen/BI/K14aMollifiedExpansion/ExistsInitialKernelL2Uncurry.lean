-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.MollifiedExpansionRepresentative

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem exists_initialKernelL2_uncurry {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (n : ℕ) :
    ∃! E : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P ≃ₗᵢ[ℝ]
        RandomInitialKernelL2 P n,
      ∀ F, ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
        E F ((ω, fun i => (z i).1), fun i => (z i).2) =
          (F : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ω z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_initialKernelL2_uncurry_provider P n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
