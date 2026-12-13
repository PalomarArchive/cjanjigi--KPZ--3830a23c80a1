-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Spec.Specification.Specification
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.PastLE
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsSplicingKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsMarkovSpecification

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem exists_markovSpecification {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    [∀ s, StandardBorelSpace (E s)] (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) :
    ∃ spec : Specification (OrderDual S) (ProcessPath E),
      (∀ s : S, spec.field s = pastLE E s ∧ IsSplicingKernel p s (spec.kernel s)) ∧
      markovLaws p = spec.gibbsStates :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.exists_markovSpecification_provider p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
