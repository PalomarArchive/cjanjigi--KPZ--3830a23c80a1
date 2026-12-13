-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import PathLaws.Frozen.KH.Cadlag.ProfileProjection
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Cadlag.PathsAux

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem measurableSpace_eq_iSup_profileProjection :
    (inferInstance : MeasurableSpace (CadlagPath C(ℝ, ℝ))) =
      ⨆ A : Finset ℝ, MeasurableSpace.comap
        (profileProjection (fun t : A => t.1))
        (inferInstance : MeasurableSpace C(ℝ, A → ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.measurableSpace_eq_iSup_profileProjection_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
