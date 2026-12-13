-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.H
import HermiteSobolev.Space.DualBorel

@[expose] public section

noncomputable section

namespace HermiteSobolev

theorem separableSpace_H : TopologicalSpace.SeparableSpace H :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.separableSpace_H_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
