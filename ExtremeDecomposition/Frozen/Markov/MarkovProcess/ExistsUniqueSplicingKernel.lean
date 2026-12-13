-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsSplicingKernel
import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsUniqueSplicingKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem existsUnique_splicingKernel {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p) (s : S) :
    ∃! pi : MarkovKernel (ProcessPath E), IsSplicingKernel p s pi :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.existsUnique_splicingKernel_provider p hp s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
