module

public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.HDual

@[expose] public section

noncomputable section

namespace HermiteSobolev

def evaluation (f : H) (φ : HDual) : ℝ := φ f

end HermiteSobolev

end

end
