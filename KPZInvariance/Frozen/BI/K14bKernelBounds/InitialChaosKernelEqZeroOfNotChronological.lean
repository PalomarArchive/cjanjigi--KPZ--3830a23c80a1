-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.KernelBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem initialChaosKernel_eq_zero_of_not_chronological (n : ℕ) (s : ℝ)
    (T : {a : ℝ // 0 < a}) (x : ℝ) (b : ℝ → ℝ) (r z : Fin n → ℝ)
    (hr : r ∉ chronologicalTimeRegion n s (s + T))
    (hb : Integrable (fun y =>
      GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, z i)) * b y)
      (volume : Measure ℝ)) :
    initialChaosKernel n s T x b r z hb = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialChaosKernel_eq_zero_of_not_chronological_provider n s T x b r z hr hb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
