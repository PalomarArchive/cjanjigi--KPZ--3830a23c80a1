module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace GreensCDRP

def strictTimeOrderedQuadruples : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 < p.2.2.1}

end GreensCDRP

end
