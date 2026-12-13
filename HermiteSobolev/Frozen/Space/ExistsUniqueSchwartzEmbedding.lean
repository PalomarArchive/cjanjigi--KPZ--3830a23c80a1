-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.IsSchwartzEmbedding
import HermiteSobolev.Space.SchwartzEmbedding

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

theorem exists_unique_schwartz_embedding :
    ∃! J : Schwartz →L[ℝ] H, IsSchwartzEmbedding J :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.exists_unique_schwartz_embedding_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
