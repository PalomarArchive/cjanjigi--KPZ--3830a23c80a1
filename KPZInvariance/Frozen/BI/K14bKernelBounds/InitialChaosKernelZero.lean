-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.KernelBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem initialChaosKernel_zero (s : ℝ) (T : {a : ℝ // 0 < a})
    (x : ℝ) (b : ℝ → ℝ) (r z : Fin 0 → ℝ)
    (hb : Integrable (fun y =>
      GreensCDRP.rhoK 0 s y (s + T) x (fun i => (r i, z i)) * b y)
      (volume : Measure ℝ)) :
    ∃ hheat : Integrable (fun y => GreensCDRP.heat T (x - y) * b y)
      (volume : Measure ℝ),
    initialChaosKernel 0 s T x b r z hb =
      initialHeatAverage T b x hheat :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialChaosKernel_zero_provider s T x b r z hb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
