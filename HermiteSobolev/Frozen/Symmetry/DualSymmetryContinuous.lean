-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.L2Actions
public import HermiteSobolev.Frozen.Symmetry.TestActions
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.Analysis.Normed.Operator.Basic
import HermiteSobolev.Symmetry.DualActions.DualSymmetryContinuous

@[expose] public section

noncomputable section

namespace HermiteSobolev

theorem dual_symmetry_continuous (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (q : Symmetry) : Continuous (dualSymmetry R q) ∧
      IsLinearMap ℝ (dualSymmetry R q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.dual_symmetry_continuous_provider ι U R q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
