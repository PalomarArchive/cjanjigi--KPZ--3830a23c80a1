module
public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyBrownianCoordinate
public import PathLaws.Frozen.KH.PoissonSimplex.WithEndpoints
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples

@[expose] public section

namespace KPZHorizon

def scaledChaosDomain (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) : Set (Fin k → ℝ × ℝ) :=
  {z | let q := PathLaws.Simplex.withEndpoints k
        (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
    ∀ i : Fin (k + 1),
      ⌊(q i.castSucc).1 * (N : ℝ)⌋ ≤ ⌊(q i.succ).1 * (N : ℝ)⌋ ∧
      ocyBrownianCoordinate N (q i.castSucc).1 (q i.castSucc).2 ≤
        ocyBrownianCoordinate N (q i.succ).1 (q i.succ).2}

end KPZHorizon

end
