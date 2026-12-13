-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.MeasurableJumpSet.MonotoneCadlagPath
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.Rat
public import PathLaws.Frozen.KH.MeasurableJumpSet.JumpSet
public import PathLaws.Frozen.KH.MeasurableJumpSet.RationalJumpCrossing
import PathLaws.Provider.KH.MeasurableJumpSet.MemJumpSetIffRationalJumpCrossing

@[expose] public section

open MeasureTheory

namespace PathLaws.Monotone

theorem mem_jumpSet_iff_rational_jump_crossing (F : MonotoneCadlagPath)
    (t : ℝ) :
    t ∈ jumpSet F.1 ↔ ∃ q : ℚ, rational_jump_crossing F.1 q t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Monotone.mem_jumpSet_iff_rational_jump_crossing_provider F t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Monotone

end
-- FROZEN_ANCHOR_SUFFIX_END
