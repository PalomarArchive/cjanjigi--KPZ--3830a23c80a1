-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.IsInclusion
import HermiteSobolev.Space.Inclusion

@[expose] public section

noncomputable section

namespace HermiteSobolev

theorem exists_unique_inclusion : ∃! ι : H →L[ℝ] L2, IsInclusion ι :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.exists_unique_inclusion_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
