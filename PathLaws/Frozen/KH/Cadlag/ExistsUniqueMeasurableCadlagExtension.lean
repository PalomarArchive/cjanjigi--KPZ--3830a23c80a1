-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import PathLaws.Frozen.KH.Cadlag.MonotoneRationalProfiles
public import PathLaws.Frozen.KH.Cadlag.RationalAbove
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Cadlag.Paths

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem existsUnique_measurable_cadlag_extension :
    ∃! ext : MonotoneRationalProfiles → CadlagPath C(ℝ, ℝ),
      Measurable ext ∧ ∀ f : MonotoneRationalProfiles, ∀ l : ℝ,
        Tendsto f.1 (rationalAbove l) (𝓝 ((ext f).1 l)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.existsUnique_measurable_cadlag_extension_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
