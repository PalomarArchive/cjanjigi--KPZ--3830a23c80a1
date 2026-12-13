module

public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section

namespace HermiteSobolev

def hermiteWeight (i : ℕ × ℕ) : ℝ := 4 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 2

end HermiteSobolev

end

end
