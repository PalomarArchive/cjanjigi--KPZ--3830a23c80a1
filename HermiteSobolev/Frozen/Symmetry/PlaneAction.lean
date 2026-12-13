module

public import HermiteSobolev.Frozen.Space.Plane
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace HermiteSobolev

def planeAction : Symmetry → (Plane → ℝ) → Plane → ℝ
  | .shift s y, f, (t, x) => f (t + s, x + y)
  | .shear s a, f, (t, x) => f (t, x + a * (t - s))
  | .timeReflection, f, (t, x) => f (-t, x)
  | .spaceReflection, f, (t, x) => f (t, -x)
  | .dilation α lam _ _, f, (t, x) => Real.sqrt (α * lam) * f (α * t, lam * x)
  | .negation, f, z => -f z

end HermiteSobolev

end

end
