-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.L2Actions
public import HermiteSobolev.Frozen.Symmetry.IsTestAction
import HermiteSobolev.Symmetry.TestActions

@[expose] public section

noncomputable section

namespace HermiteSobolev

theorem exists_unique_test_actions (ι : Inclusion) (U : L2Actions) :
    ∃! R : Symmetry → H ≃L[ℝ] H, IsTestAction ι U R :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.exists_unique_test_actions_provider ι U
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
