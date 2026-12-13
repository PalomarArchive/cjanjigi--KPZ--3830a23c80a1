-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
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

theorem eq_of_rational_spatial_eval_map_eq
    (μ ν : Measure (CadlagPath C(ℝ, ℝ))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (A B : Finset ℚ),
      μ.map (fun F (q : A) (x : B) => F.1 (q.1 : ℝ) (x.1 : ℝ)) =
        ν.map (fun F (q : A) (x : B) => F.1 (q.1 : ℝ) (x.1 : ℝ))) : μ = ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.eq_of_rational_spatial_eval_map_eq_provider μ ν h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
