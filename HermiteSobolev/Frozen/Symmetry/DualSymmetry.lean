module

public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.InverseSymmetry
public import HermiteSobolev.Frozen.Symmetry.L2Actions
public import HermiteSobolev.Frozen.Symmetry.TestActions
public import HermiteSobolev.Frozen.Symmetry.DualPullback

@[expose] public section

noncomputable section

namespace HermiteSobolev

def dualSymmetry {ι : Inclusion} {U : L2Actions} (R : TestActions ι U)
    (q : Symmetry) : HDual →L[ℝ] HDual :=
  dualPullback (R.val (inverseSymmetry q)).toContinuousLinearMap

end HermiteSobolev

end

end
