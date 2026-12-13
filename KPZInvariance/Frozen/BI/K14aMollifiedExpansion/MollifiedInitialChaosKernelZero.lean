-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.MollifiedExpansionAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem mollifiedInitialChaosKernel_zero
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) (b : ℝ → ℝ)
    (r z : Fin 0 → ℝ)
    (hb : ∀ u : Fin 0 → ℝ, Integrable (fun y =>
      GreensCDRP.rhoK 0 s y (s + T) x (fun i => (r i, u i)) * b y))
    (hc : Integrable (fun u : Fin 0 → ℝ =>
      initialChaosKernel 0 s T x b r u (hb u) * ∏ i, φ.rescale ε (u i - z i))) :
    ∃ hheat : Integrable (fun y => GreensCDRP.heat T (x - y) * b y),
      mollifiedInitialChaosKernel φ ε 0 s T x b r z hb hc =
        initialHeatAverage T b x hheat :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedInitialChaosKernel_zero_provider φ ε s T x b r z hb hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
