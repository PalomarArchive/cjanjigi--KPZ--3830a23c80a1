-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.JumpSimplex
public import Mathlib.Topology.Order.Compact
import PathLaws.Provider.DL.FiniteLastPassage.IsCompactJumpSimplex

@[expose] public section

namespace PathLaws.DL

theorem isCompact_jumpSimplex (k : ℕ) (xy : TimeInterval) :
    IsCompact (jumpSimplex k xy) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.isCompact_jumpSimplex_provider k xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
