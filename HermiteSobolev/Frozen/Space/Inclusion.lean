module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.IsInclusion

@[expose] public section

noncomputable section

namespace HermiteSobolev

abbrev Inclusion := {ι : H →L[ℝ] L2 // IsInclusion ι}

end HermiteSobolev

end

end
