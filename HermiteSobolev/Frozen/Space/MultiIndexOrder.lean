module

public import Mathlib.Data.Prod.Basic
public import Mathlib.Data.Nat.Basic

@[expose] public section

noncomputable section

namespace HermiteSobolev

def multiIndexOrder (α : ℕ × ℕ) : ℕ := α.1 + α.2

end HermiteSobolev

end

end
