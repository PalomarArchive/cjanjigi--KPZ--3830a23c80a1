module
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosDomain
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace KPZHorizon

noncomputable def scaledChaosMajorant (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (z : Fin k → ℝ × ℝ) : ℝ :=
  (scaledChaosDomain k N p).indicator (fun z =>
    let q := PathLaws.Simplex.withEndpoints k
      (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
    (N : ℝ) ^ (k + 1) / Real.sqrt Real.pi ^ (k + 1) *
      Real.exp (-2 * (ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
        ocyBrownianCoordinate N p.1.1 p.1.2.1)) *
      (2 : ℝ) ^ (2 * (⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋).toNat) *
      ∏ i : Fin (k + 1),
        let d := (⌊(q i.succ).1 * (N : ℝ)⌋ -
          ⌊(q i.castSucc).1 * (N : ℝ)⌋).toNat
        (ocyBrownianCoordinate N (q i.succ).1 (q i.succ).2 -
          ocyBrownianCoordinate N (q i.castSucc).1 (q i.castSucc).2) ^ (2 * d) /
          (((2 * d).factorial : ℝ) * Real.sqrt (max d 1 : ℕ))) z

end KPZHorizon

end
