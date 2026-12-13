-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.MeasurableJumpSet.MonotoneCadlagPath
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.Rat
public import PathLaws.Frozen.KH.MeasurableJumpSet.RationalJumpCrossing
import PathLaws.Provider.KH.MeasurableJumpSet.RationalJumpCrossingUnique

@[expose] public section

open MeasureTheory

namespace PathLaws.Monotone

theorem rational_jump_crossing_unique (F : MonotoneCadlagPath)
    (q : ℚ) (s t : ℝ) (hs : rational_jump_crossing F.1 q s)
    (ht : rational_jump_crossing F.1 q t) : s = t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Monotone.rational_jump_crossing_unique_provider F q s t hs ht
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Monotone

end
-- FROZEN_ANCHOR_SUFFIX_END
