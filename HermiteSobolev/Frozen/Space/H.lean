module

public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section

namespace HermiteSobolev

abbrev H := lp (fun _ : ℕ × ℕ => ℝ) 2

end HermiteSobolev

end

end
