-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Convergence.WholeLineProducts

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace PathLaws.WholeLine

theorem isTightMeasureSet_finite_profiles_of_marginals
    {ι : Type*} [Fintype ι] (S : Set (ProbabilityMeasure (ι → C(ℝ, ℝ))))
    (h : ∀ i : ι, IsTightMeasureSet
      ((fun P : ProbabilityMeasure (ι → C(ℝ, ℝ)) =>
        (P.map (fun f => f i)).toMeasure) '' S)) :
    IsTightMeasureSet
      ((fun P : ProbabilityMeasure (ι → C(ℝ, ℝ)) => P.toMeasure) '' S) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.WholeLine.isTightMeasureSet_finite_profiles_of_marginals_provider S h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.WholeLine

end
-- FROZEN_ANCHOR_SUFFIX_END
