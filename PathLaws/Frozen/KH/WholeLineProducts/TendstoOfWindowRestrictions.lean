-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.WholeLineProducts.RestrictToWindow
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Convergence.WholeLineProducts

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.WholeLine

theorem tendsto_of_window_restrictions
    (Q : ℕ → ProbabilityMeasure C(ℝ, ℝ)) (P : ProbabilityMeasure C(ℝ, ℝ))
    (h : ∀ m : ℕ, Tendsto (fun n => (Q n).map (restrictToWindow m)) atTop
      (𝓝 (P.map (restrictToWindow m)))) : Tendsto Q atTop (𝓝 P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.WholeLine.tendsto_of_window_restrictions_provider Q P h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.WholeLine

end
-- FROZEN_ANCHOR_SUFFIX_END
