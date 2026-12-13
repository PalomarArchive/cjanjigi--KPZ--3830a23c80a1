module

public import KPZHorizon.OCY.FixedOrderTransport

@[expose] public section

open MeasureTheory Filter Topology

namespace KPZHorizon

/-- H `856`, `rhointcomp`, and `prelimitint`, KH-E49: the scaled majorants
converge almost everywhere and in total mass to the squared heat kernel. -/
theorem scaled_chaos_majorant_integral_tendsto_provider (k : ℕ)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    (∀ N : ℕ+, Integrable (scaledChaosMajorant k N p) volume) ∧
    Integrable (fun z => GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2)
      volume ∧
    (∀ᵐ z ∂(volume : Measure (Fin k → ℝ × ℝ)),
      Tendsto (fun N : ℕ+ => scaledChaosMajorant k N p z) atTop
        (𝓝 (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2))) ∧
    Tendsto (fun N : ℕ+ => ∫ z, scaledChaosMajorant k N p z) atTop
      (𝓝 (∫ z, GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2)) :=
  FixedOrder.scaled_chaos_majorant_integral_tendsto_impl k p

end KPZHorizon

end
