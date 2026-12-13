module

public import HermiteSobolev.Frozen.Symmetry.Symmetry

@[expose] public section

noncomputable section

namespace HermiteSobolev

def inverseSymmetry : Symmetry → Symmetry
  | .shift s y => .shift (-s) (-y)
  | .shear s a => .shear s (-a)
  | .timeReflection => .timeReflection
  | .spaceReflection => .spaceReflection
  | .dilation α lam hα hlam => .dilation α⁻¹ lam⁻¹ (inv_pos.mpr hα) (inv_pos.mpr hlam)
  | .negation => .negation

end HermiteSobolev

end

end
