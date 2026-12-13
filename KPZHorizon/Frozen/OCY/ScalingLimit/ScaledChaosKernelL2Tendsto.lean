-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosKernel
public import GreensCDRP.Frozen.Assumptions.RhoK
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import KPZHorizon.Provider.OCY.ScalingLimit.ScaledChaosKernelL2Tendsto

@[expose] public section

open MeasureTheory Filter Topology

namespace KPZHorizon

theorem scaled_chaos_kernel_l2_tendsto (k : ℕ)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    (∀ N : ℕ+, MemLp (scaledChaosKernel k N p) 2 volume) ∧
    MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume ∧
    (∀ N : ℕ+, Integrable (fun z => (scaledChaosKernel k N p z -
      GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) volume) ∧
    Tendsto (fun N : ℕ+ => ∫ z, (scaledChaosKernel k N p z -
      GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.scaled_chaos_kernel_l2_tendsto_provider k p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
