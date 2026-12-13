-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.MeasurableJumpSet.MonotoneCadlagPath
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.Rat
public import PathLaws.Frozen.KH.MeasurableJumpSet.JumpSet
import PathLaws.Provider.KH.MeasurableJumpSet.CountableJumpSet

@[expose] public section

open MeasureTheory

namespace PathLaws.Monotone

theorem countable_jumpSet (F : MonotoneCadlagPath) :
    (jumpSet F.1).Countable :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Monotone.countable_jumpSet_provider F
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Monotone

end
-- FROZEN_ANCHOR_SUFFIX_END
