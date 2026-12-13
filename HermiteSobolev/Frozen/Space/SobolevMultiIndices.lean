module

public import HermiteSobolev.Frozen.Space.MultiIndexOrder
public import Mathlib.Data.Finset.Prod

@[expose] public section

noncomputable section

namespace HermiteSobolev

def sobolevMultiIndices : Finset (ℕ × ℕ) :=
  (Finset.range 5 ×ˢ Finset.range 5).filter (fun α => multiIndexOrder α ≤ 4)

end HermiteSobolev

end

end
