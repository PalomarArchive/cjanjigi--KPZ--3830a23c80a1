module

public import KPZHorizon.OCY.FixedOrderTransport

@[expose] public section

open MeasureTheory Filter Topology

namespace KPZHorizon

/-- H `L2diffWN`, KH-E49: the fixed-order scaled Poisson kernel converges in
L² to the ordered heat-kernel product. -/
theorem scaled_chaos_kernel_l2_tendsto_provider (k : ℕ)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    (∀ N : ℕ+, MemLp (scaledChaosKernel k N p) 2 volume) ∧
    MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume ∧
    (∀ N : ℕ+, Integrable (fun z => (scaledChaosKernel k N p z -
      GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) volume) ∧
    Tendsto (fun N : ℕ+ => ∫ z, (scaledChaosKernel k N p z -
      GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) atTop (𝓝 0) :=
  FixedOrder.scaled_chaos_kernel_l2_tendsto_impl k p

end KPZHorizon

end
