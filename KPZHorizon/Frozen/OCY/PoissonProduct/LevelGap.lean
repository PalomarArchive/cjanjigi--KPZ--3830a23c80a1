module

public import PathLaws.Frozen.KH.PoissonSimplex.WithEndpoints
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelSimplex

@[expose] public section


namespace KPZHorizon

def levelGap (k : ℕ) (m n : ℤ) (v : levelSimplex k m n) (i : Fin (k + 1)) : ℕ :=
  (PathLaws.Simplex.withEndpoints k m n v.val i.succ -
    PathLaws.Simplex.withEndpoints k m n v.val i.castSucc).toNat

end KPZHorizon

end
