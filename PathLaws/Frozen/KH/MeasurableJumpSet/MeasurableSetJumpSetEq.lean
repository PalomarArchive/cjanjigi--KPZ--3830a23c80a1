-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.MeasurableJumpSet.MonotoneCadlagPath
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.Rat
public import PathLaws.Frozen.KH.MeasurableJumpSet.JumpSet
import PathLaws.Provider.KH.MeasurableJumpSet.MeasurableSetJumpSetEq

@[expose] public section

open MeasureTheory

namespace PathLaws.Monotone

theorem measurableSet_jumpSet_eq :
    MeasurableSet {p : MonotoneCadlagPath × MonotoneCadlagPath |
      jumpSet p.1.1 = jumpSet p.2.1} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Monotone.measurableSet_jumpSet_eq_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Monotone

end
-- FROZEN_ANCHOR_SUFFIX_END
