module

public import HermiteSobolev.Frozen.Space.Plane
public import HermiteSobolev.Frozen.Hermite.Hermite

@[expose] public section

noncomputable section

namespace HermiteSobolev

def planeHermite (i : ℕ × ℕ) (z : Plane) : ℝ := hermite i.1 z.1 * hermite i.2 z.2

end HermiteSobolev

end

end
