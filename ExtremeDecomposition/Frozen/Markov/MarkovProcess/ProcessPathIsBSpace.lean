-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
import ExtremeDecomposition.Provider.Markov.MarkovProcess.ProcessPathIsBSpace

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem processPath_isBSpace {S : Type*} [Countable S] (E : S → Type*)
    [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)] :
    IsBSpace (ProcessPath E) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.processPath_isBSpace_provider E
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
