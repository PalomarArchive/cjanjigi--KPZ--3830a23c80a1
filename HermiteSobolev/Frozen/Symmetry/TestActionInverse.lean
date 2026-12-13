-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.InverseSymmetry
public import HermiteSobolev.Frozen.Symmetry.L2Actions
public import HermiteSobolev.Frozen.Symmetry.TestActions
import HermiteSobolev.Symmetry.DualActions

@[expose] public section

noncomputable section

namespace HermiteSobolev

theorem test_action_inverse (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (q : Symmetry) : R.val (inverseSymmetry q) = (R.val q).symm :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.test_action_inverse_provider ι U R q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
