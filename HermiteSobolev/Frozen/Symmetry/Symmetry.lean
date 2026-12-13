module

public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section

namespace HermiteSobolev

inductive Symmetry where
  | shift (s y : ℝ)
  | shear (s a : ℝ)
  | timeReflection
  | spaceReflection
  | dilation (α lam : ℝ) (hα : 0 < α) (hlam : 0 < lam)
  | negation

end HermiteSobolev

end

end
