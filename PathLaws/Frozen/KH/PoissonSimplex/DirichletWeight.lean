module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PathLaws.Frozen.KH.PoissonSimplex.OrderedSimplex
public import PathLaws.Frozen.KH.PoissonSimplex.Gap

@[expose] public section


namespace PathLaws.Simplex

noncomputable def dirichletWeight (k : ℕ) (x y : ℝ) (a : Fin (k + 1) → ℝ)
    (v : orderedSimplex k x y) : ℝ :=
  ∏ i : Fin (k + 1), gap k x y v i ^ (a i - 1)

end PathLaws.Simplex

end
