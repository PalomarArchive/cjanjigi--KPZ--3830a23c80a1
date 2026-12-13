module

public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.L2Actions

@[expose] public section

noncomputable section

namespace HermiteSobolev

def IsTestAction (ι : Inclusion) (U : L2Actions) (R : Symmetry → H ≃L[ℝ] H) : Prop :=
  ∀ (q : Symmetry) (f : H), ι.val (R q f) = U.val q (ι.val f)

end HermiteSobolev

end

end
