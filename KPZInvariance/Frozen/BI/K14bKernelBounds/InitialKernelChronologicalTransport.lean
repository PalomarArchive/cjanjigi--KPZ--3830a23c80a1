-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.KernelBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem initial_kernel_chronological_transport {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (n : ℕ) (F : RandomInitialKernelL2 P n) :
    MemLp (fun q : Ω × (Fin n → ℝ × ℝ) =>
      F ((q.1, fun i => (q.2 i).1), fun i => (q.2 i).2)) 2 (P.prod volume) ∧
    eLpNorm (fun q : Ω × (Fin n → ℝ × ℝ) =>
      F ((q.1, fun i => (q.2 i).1), fun i => (q.2 i).2)) 2 (P.prod volume) =
        ENNReal.ofReal ‖F‖ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initial_kernel_chronological_transport_provider P n F
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
