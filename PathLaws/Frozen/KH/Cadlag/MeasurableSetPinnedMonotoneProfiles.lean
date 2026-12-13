-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.PinnedProfiles
public import PathLaws.Frozen.KH.Cadlag.MonotoneIncrements
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Cadlag.PathsAux

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem measurableSet_pinned_monotone_profiles :
    MeasurableSet {f : ℚ → C(ℝ, ℝ) | pinned_profiles f ∧ monotone_increments f} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.measurableSet_pinned_monotone_profiles_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
