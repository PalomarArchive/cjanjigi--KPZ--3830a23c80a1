-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosMajorant
public import GreensCDRP.Frozen.Assumptions.RhoK
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZHorizon.Provider.OCY.ScalingLimit.ScaledChaosMajorantIntegralTendsto

@[expose] public section

open MeasureTheory Filter Topology

namespace KPZHorizon

theorem scaled_chaos_majorant_integral_tendsto (k : ℕ)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    (∀ N : ℕ+, Integrable (scaledChaosMajorant k N p) volume) ∧
    Integrable (fun z => GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2)
      volume ∧
    (∀ᵐ z ∂(volume : Measure (Fin k → ℝ × ℝ)),
      Tendsto (fun N : ℕ+ => scaledChaosMajorant k N p z) atTop
        (𝓝 (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2))) ∧
    Tendsto (fun N : ℕ+ => ∫ z, scaledChaosMajorant k N p z) atTop
      (𝓝 (∫ z, GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.scaled_chaos_majorant_integral_tendsto_provider k p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
