-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.JumpSimplex
import PathLaws.Provider.DL.FiniteLastPassage.JumpSimplexNonempty

@[expose] public section

namespace PathLaws.DL

theorem jumpSimplex_nonempty (k : ℕ) (xy : TimeInterval) :
    (jumpSimplex k xy).Nonempty :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.jumpSimplex_nonempty_provider k xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
