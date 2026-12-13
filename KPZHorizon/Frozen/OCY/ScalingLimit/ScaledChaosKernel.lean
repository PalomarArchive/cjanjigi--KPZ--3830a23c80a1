module
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosDomain
public import KPZHorizon.Frozen.OCY.PoissonHeat.PN

@[expose] public section

namespace KPZHorizon

noncomputable def scaledChaosKernel (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (z : Fin k → ℝ × ℝ) : ℝ :=
  (scaledChaosDomain k N p).indicator (fun z =>
    let q := PathLaws.Simplex.withEndpoints k
      (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
    ∏ i : Fin (k + 1), pN N (q i.succ).1 (q i.succ).2
      (q i.castSucc).1 (q i.castSucc).2) z

end KPZHorizon

end
