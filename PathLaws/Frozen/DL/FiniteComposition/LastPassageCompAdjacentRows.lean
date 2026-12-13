-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import PathLaws.Frozen.DL.FiniteComposition.LeftOfSeam
public import PathLaws.Frozen.DL.FiniteComposition.RightOfSeam
public import PathLaws.Frozen.DL.FiniteComposition.PrefixRows
public import PathLaws.Frozen.DL.FiniteComposition.AdjacentRowSuffix
import PathLaws.Provider.DL.FiniteComposition.LastPassageCompAdjacentRows

@[expose] public section

namespace PathLaws.DL

theorem lastPassage_comp_adjacent_rows (a b : ℕ) (f : RowProfiles (a + b + 1))
    (xy : TimeInterval) :
    lastPassage f xy =
      sSup (Set.range (fun z : Set.Icc xy.val.1 xy.val.2 =>
        lastPassage (prefixRows (a := a) (b := b + 1) f)
            (TimeInterval.leftOfSeam xy z) +
          lastPassage (adjacentRowSuffix (a := a) (b := b) f)
            (TimeInterval.rightOfSeam xy z))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.lastPassage_comp_adjacent_rows_provider a b f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
