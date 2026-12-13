-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.WholeLineProducts.RestrictToWindow
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Convergence.WholeLineProducts

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace PathLaws.WholeLine

theorem isTightMeasureSet_iff_window_restrictions
    (S : Set (ProbabilityMeasure C(ℝ, ℝ))) :
    IsTightMeasureSet ((fun P : ProbabilityMeasure C(ℝ, ℝ) => P.toMeasure) '' S) ↔
      ∀ m : ℕ, IsTightMeasureSet
        ((fun P : ProbabilityMeasure C(ℝ, ℝ) =>
          (P.map (restrictToWindow m)).toMeasure) '' S) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.WholeLine.isTightMeasureSet_iff_window_restrictions_provider S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.WholeLine

end
-- FROZEN_ANCHOR_SUFFIX_END
