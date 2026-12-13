-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.MollifiedExpansion

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem initialChaosKernel_mem_initialChronologicalKernelSpace
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ)
    (K : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
    (hK : ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
      ∃ hb : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x z *
        initialProfile (S.B ω) 0 y),
        K ω z = initialChaosKernel n s T x (initialProfile (S.B ω) 0)
          (fun i => (z i).1) (fun i => (z i).2) hb) :
    K ∈ initialChronologicalKernelSpace P S.B n :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialChaosKernel_mem_initialChronologicalKernelSpace_provider P S n s T x K hK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
