-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.L2Actions
public import HermiteSobolev.Frozen.Symmetry.TestActions
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
import HermiteSobolev.Symmetry.DualActions.ExistsUniqueDualAutomorphisms

@[expose] public section

noncomputable section

namespace HermiteSobolev

theorem exists_unique_dual_automorphisms (ι : Inclusion) (U : L2Actions)
    (R : TestActions ι U) :
    ∃! G : Symmetry → HDual ≃L[ℝ] HDual,
      ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.exists_unique_dual_automorphisms_provider ι U R
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
