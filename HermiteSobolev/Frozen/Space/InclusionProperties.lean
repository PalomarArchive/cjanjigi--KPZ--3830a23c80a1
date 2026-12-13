-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Inclusion
import HermiteSobolev.Space.Inclusion.InclusionProperties

@[expose] public section

noncomputable section

namespace HermiteSobolev

theorem inclusion_properties (ι : Inclusion) :
    Continuous ι.val ∧ Function.Injective ι.val ∧ DenseRange ι.val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.inclusion_properties_provider ι
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
