module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace GreensCDRP

def dyadicPoints (d : ℕ) : Set (Fin d → ℝ) :=
  {r | ∃ k : Fin d → ℤ, ∃ n : Fin d → ℕ, ∀ i, r i = (k i : ℝ) / 2 ^ n i}

end GreensCDRP

end
