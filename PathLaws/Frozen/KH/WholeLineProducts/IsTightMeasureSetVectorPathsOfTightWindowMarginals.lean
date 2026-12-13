-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.WholeLineProducts.RestrictToWindow
public import PathLaws.Frozen.KH.WholeLineProducts.ProfileCoordinate
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Convergence.WholeLineProducts

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace PathLaws.WholeLine

theorem isTightMeasureSet_vector_paths_of_tight_window_marginals
    {ι : Type*} [Fintype ι] (S : Set (ProbabilityMeasure C(ℝ, ι → ℝ)))
    (h : ∀ (i : ι) (m : ℕ), IsTightMeasureSet
      ((fun P : ProbabilityMeasure C(ℝ, ι → ℝ) =>
        (P.map (fun f => restrictToWindow m (profileCoordinate i f))).toMeasure) '' S)) :
    IsTightMeasureSet
      ((fun P : ProbabilityMeasure C(ℝ, ι → ℝ) => P.toMeasure) '' S) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.WholeLine.isTightMeasureSet_vector_paths_of_tight_window_marginals_provider S h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.WholeLine

end
-- FROZEN_ANCHOR_SUFFIX_END
