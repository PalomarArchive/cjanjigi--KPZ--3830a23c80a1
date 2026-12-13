module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.PNat.Basic

@[expose] public section

namespace PathLaws.FlooredSimplex

noncomputable def endpointOffset (L : ℝ) (N : ℕ+) (m : ℤ) : ℝ :=
  (m : ℝ) - (N : ℝ) * L

end PathLaws.FlooredSimplex

end
