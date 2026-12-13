-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.WholeLineProducts.RestrictToWindow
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

theorem tendsto_of_tight_window_restrictions_of_fdd
    (Q : ℕ → ProbabilityMeasure C(ℝ, ℝ)) (P : ProbabilityMeasure C(ℝ, ℝ))
    (htight : ∀ m : ℕ, IsTightMeasureSet
      (range (fun n => ((Q n).map (restrictToWindow m)).toMeasure)))
    (hfdd : ∀ A : Finset ℝ,
      Tendsto (fun n => (Q n).map (finiteSpatialEval A)) atTop
        (𝓝 (P.map (finiteSpatialEval A)))) : Tendsto Q atTop (𝓝 P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.WholeLine.tendsto_of_tight_window_restrictions_of_fdd_provider Q P htight hfdd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.WholeLine

end
-- FROZEN_ANCHOR_SUFFIX_END
