-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
import PathLaws.Provider.DL.FiniteLastPassage.LastPassageAttained

@[expose] public section

namespace PathLaws.DL

theorem lastPassage_attained {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    ∃ t : jumpSimplex k xy, pathLength f xy t = lastPassage f xy ∧
      ∀ u : jumpSimplex k xy, pathLength f xy u ≤ pathLength f xy t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.lastPassage_attained_provider f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
