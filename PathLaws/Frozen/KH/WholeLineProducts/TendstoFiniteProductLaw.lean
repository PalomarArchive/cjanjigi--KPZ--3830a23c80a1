-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.WholeLineProducts.FiniteProductLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Convergence.WholeLineProducts

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.WholeLine

theorem tendsto_finiteProductLaw {ι : Type*} [Fintype ι]
    (Q : ℕ → ι → ProbabilityMeasure C(ℝ, ℝ)) (P : ι → ProbabilityMeasure C(ℝ, ℝ))
    (h : ∀ i : ι, Tendsto (fun n => Q n i) atTop (𝓝 (P i))) :
    Tendsto (fun n => finiteProductLaw (Q n)) atTop (𝓝 (finiteProductLaw P)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.WholeLine.tendsto_finiteProductLaw_provider Q P h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.WholeLine

end
-- FROZEN_ANCHOR_SUFFIX_END
