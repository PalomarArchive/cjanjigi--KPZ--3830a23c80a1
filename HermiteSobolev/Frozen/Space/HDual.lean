module

public import HermiteSobolev.Frozen.Space.H
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

@[expose] public section

noncomputable section

namespace HermiteSobolev

abbrev HDual := StrongDual ℝ H

end HermiteSobolev

end

end
