module

public import HermiteSobolev.Frozen.Space.Plane
public import HermiteSobolev.Frozen.Space.Schwartz
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

def timeDeriv (f : Schwartz) : Schwartz :=
  (SchwartzMap.evalCLM ℝ Plane ℝ (1, 0)) (SchwartzMap.fderivCLM ℝ Plane ℝ f)

end HermiteSobolev

end

end
