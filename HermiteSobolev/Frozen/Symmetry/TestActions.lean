module

public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.L2Actions
public import HermiteSobolev.Frozen.Symmetry.IsTestAction

@[expose] public section

noncomputable section

namespace HermiteSobolev

abbrev TestActions (ι : Inclusion) (U : L2Actions) :=
  {R : Symmetry → H ≃L[ℝ] H // IsTestAction ι U R}

end HermiteSobolev

end

end
