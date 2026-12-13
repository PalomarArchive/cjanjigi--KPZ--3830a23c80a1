module

public import PathLaws.Frozen.KH.PoissonSimplex.Q
public import PathLaws.Frozen.KH.PoissonSimplex.WithEndpoints
public import PathLaws.Frozen.KH.PoissonSimplex.OrderedSimplex
public import PathLaws.Frozen.KH.PoissonSimplex.Gap
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelSimplex

@[expose] public section


namespace KPZHorizon

noncomputable def poissonSqProduct (k : ℕ) (m n : ℤ) (x y : ℝ)
    (nv : levelSimplex k m n) (yv : PathLaws.Simplex.orderedSimplex k x y) : ℝ :=
  ∏ i : Fin (k + 1),
    PathLaws.Poisson.q
      (PathLaws.Simplex.withEndpoints k m n nv.val i.succ -
        PathLaws.Simplex.withEndpoints k m n nv.val i.castSucc)
      (PathLaws.Simplex.gap k x y yv i) ^ 2

end KPZHorizon

end
