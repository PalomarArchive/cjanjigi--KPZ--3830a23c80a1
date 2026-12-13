module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace GreensCDRP

noncomputable def dilationFun (α l : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => Real.sqrt (α * l) * f (α * p.1, l * p.2)

end GreensCDRP

end
