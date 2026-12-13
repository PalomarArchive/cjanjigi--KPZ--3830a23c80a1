module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredSimplex

@[expose] public section

namespace PathLaws.FlooredSimplex

noncomputable def flooredWeight (k : ℕ) (N : ℕ+) (m : ℤ)
    (v : flooredSimplex k N m) : ℝ :=
  (∏ i : Fin k, Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * v.val i⌋ 1 : ℤ))) *
    Real.sqrt ((N : ℝ) / (max (m - ∑ i : Fin k, ⌊(N : ℝ) * v.val i⌋) 1 : ℤ))

end PathLaws.FlooredSimplex

end
