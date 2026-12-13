module

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Hermite.TimeDeriv
public import HermiteSobolev.Frozen.Hermite.SpaceDeriv

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

def partialDeriv (α : ℕ × ℕ) (f : Schwartz) : Schwartz :=
  (timeDeriv^[α.1]) ((spaceDeriv^[α.2]) f)

end HermiteSobolev

end

end
