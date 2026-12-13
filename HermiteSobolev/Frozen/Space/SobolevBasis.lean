module

public import HermiteSobolev.Frozen.Space.H

@[expose] public section

noncomputable section

namespace HermiteSobolev

def sobolevBasis : HilbertBasis (ℕ × ℕ) ℝ H :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)

end HermiteSobolev

end

end
