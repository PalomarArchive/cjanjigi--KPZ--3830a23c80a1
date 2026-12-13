-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.WholeLineProducts.RestrictToWindow
public import PathLaws.Frozen.KH.WholeLineProducts.ProfileCoordinate
public import PathLaws.Frozen.KH.WholeLineProducts.FiniteSpatialEval
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Convergence.WholeLineProducts

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.WholeLine

theorem tendsto_vector_paths_of_tight_window_marginals_of_fdd
    {ι : Type*} [Fintype ι] (Q : ℕ → ProbabilityMeasure C(ℝ, ι → ℝ))
    (P : ProbabilityMeasure C(ℝ, ι → ℝ))
    (htight : ∀ (i : ι) (m : ℕ), IsTightMeasureSet
      (range (fun n => ((Q n).map
        (fun f => restrictToWindow m (profileCoordinate i f))).toMeasure)))
    (hfdd : ∀ A : Finset ℝ,
      Tendsto (fun n => (Q n).map (finiteSpatialEval A)) atTop
        (𝓝 (P.map (finiteSpatialEval A)))) : Tendsto Q atTop (𝓝 P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.WholeLine.tendsto_vector_paths_of_tight_window_marginals_of_fdd_provider Q P htight hfdd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.WholeLine

end
-- FROZEN_ANCHOR_SUFFIX_END
