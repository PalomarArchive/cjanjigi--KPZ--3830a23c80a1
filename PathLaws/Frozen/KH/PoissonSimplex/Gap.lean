module

public import PathLaws.Frozen.KH.PoissonSimplex.WithEndpoints
public import PathLaws.Frozen.KH.PoissonSimplex.OrderedSimplex

@[expose] public section


namespace PathLaws.Simplex

noncomputable def gap (k : ℕ) (x y : ℝ) (v : orderedSimplex k x y)
    (i : Fin (k + 1)) : ℝ :=
  withEndpoints k x y v.val i.succ - withEndpoints k x y v.val i.castSucc

end PathLaws.Simplex

end
