module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import PathLaws.Frozen.KH.PoissonSimplex.OrderedSimplex
public import PathLaws.Frozen.KH.PoissonSimplex.Gap

@[expose] public section


namespace PathLaws.Simplex

noncomputable def monomialWeight (k : ℕ) (x y : ℝ) (p : Fin (k + 1) → ℕ)
    (v : orderedSimplex k x y) : ℝ :=
  ∏ i : Fin (k + 1), gap k x y v i ^ p i

end PathLaws.Simplex

end
