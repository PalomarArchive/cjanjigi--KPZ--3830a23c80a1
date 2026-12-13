module

public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.HDual
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

noncomputable section

namespace HermiteSobolev

def dualPullback (R : H →L[ℝ] H) : HDual →L[ℝ] HDual :=
  (ContinuousLinearMap.compL ℝ H H ℝ).flip R

end HermiteSobolev

end

end
