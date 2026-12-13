module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section



namespace GaussianAnalysis

noncomputable def wickExp {H Ω : Type*} [NormedAddCommGroup H] (W : H → Ω → ℝ) (h : H) (ω : Ω) : ℝ :=
  Real.exp (W h ω - ‖h‖ ^ 2 / 2)

end GaussianAnalysis

end
