-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.PathLength
public import Mathlib.Topology.Order.Compact
import PathLaws.Provider.DL.FiniteLastPassage.PathLengthRangeCompactBounded

@[expose] public section

namespace PathLaws.DL

theorem pathLength_range_compact_bounded {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    (Set.range (pathLength f xy)).Nonempty ∧
      IsCompact (Set.range (pathLength f xy)) ∧
      BddAbove (Set.range (pathLength f xy)) ∧
      BddBelow (Set.range (pathLength f xy)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.pathLength_range_compact_bounded_provider f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
