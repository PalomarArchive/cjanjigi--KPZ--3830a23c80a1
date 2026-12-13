module

public import KPZHorizon.Frozen.OCY.Chaos.SdChaosDomain
public import PathLaws.Frozen.KH.PoissonSimplex.Q
public import PathLaws.Frozen.KH.PoissonSimplex.WithEndpoints

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

noncomputable def sdChaosKernel (k : ℕ) (mn : LevelInterval)
    (xy : OrderedEndpoints) (z : Fin k → ℤ × ℝ) : ℝ :=
  (sdChaosDomain k mn xy).indicator (fun z =>
    ∏ i : Fin (k + 1),
      PathLaws.Poisson.q
        (PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 (fun j => (z j).1) i.succ -
          PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 (fun j => (z j).1) i.castSucc)
        (PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 (fun j => (z j).2) i.succ -
          PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 (fun j => (z j).2) i.castSucc)) z

end KPZHorizon

end
