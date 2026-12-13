-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.IsL2Action
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import HermiteSobolev.Symmetry.L2Actions

@[expose] public section

noncomputable section

namespace HermiteSobolev

theorem exists_unique_l2_actions :
    ∃! U : Symmetry → L2 ≃ₗᵢ[ℝ] L2, IsL2Action U :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.exists_unique_l2_actions_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
