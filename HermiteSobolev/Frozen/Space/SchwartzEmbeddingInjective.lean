-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.SchwartzEmbedding
import HermiteSobolev.Space.CoreIdentification.SchwartzEmbeddingInjective

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

theorem schwartz_embedding_injective (J : SchwartzEmbedding) :
    Function.Injective J.val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.schwartz_embedding_injective_provider J
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
