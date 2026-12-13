module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PathLaws.Frozen.KH.FlooredSimplexLimit.PositiveSimplex

@[expose] public section

namespace PathLaws.FlooredSimplex

noncomputable def limitWeight (k : ℕ) (L : ℝ) (v : positiveSimplex k L) : ℝ :=
  (∏ i : Fin k, 1 / Real.sqrt (v.val i)) / Real.sqrt (L - ∑ i : Fin k, v.val i)

end PathLaws.FlooredSimplex

end
