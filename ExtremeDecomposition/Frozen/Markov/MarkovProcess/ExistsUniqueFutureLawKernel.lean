-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.FuturePath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsFutureLaw
import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsUniqueFutureLawKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem existsUnique_futureLawKernel {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p) (s : S) :
    ∃! Q : {Q : Kernel (E s) (FuturePath E s) // IsMarkovKernel Q},
      ∀ x : E s, IsFutureLaw p s x ⟨Q.val x, Q.property.isProbabilityMeasure x⟩ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.existsUnique_futureLawKernel_provider p hp s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
