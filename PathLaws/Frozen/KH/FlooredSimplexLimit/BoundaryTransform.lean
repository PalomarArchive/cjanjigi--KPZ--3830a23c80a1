module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace PathLaws.FlooredSimplex

noncomputable def boundaryTransform (k : ℕ) (L : ℝ) (N : ℕ+)
    (v : Fin k → ℝ) : Fin k → ℝ :=
  fun i => if i.val = 0 then
    ((k + 1 : ℕ) : ℝ) / (N : ℝ) + L - ∑ j : Fin k, v j else v i

end PathLaws.FlooredSimplex

end
