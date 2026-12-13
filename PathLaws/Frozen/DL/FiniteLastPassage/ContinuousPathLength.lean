-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.PathLength
import PathLaws.Provider.DL.FiniteLastPassage.ContinuousPathLength

@[expose] public section

namespace PathLaws.DL

theorem continuous_pathLength {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    Continuous (pathLength f xy) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.continuous_pathLength_provider f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
