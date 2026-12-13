-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.IsAsymptoticallyHSufficient
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovTailField
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsSplicingKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
import ExtremeDecomposition.Provider.Markov.MarkovProcess.MarkovOpenEndpointHsufficient

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem markov_openEndpoint_hsufficient {S : Type*} [LinearOrder S] [Countable S]
    [Nonempty S] [NoMinOrder S] {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    [∀ s, StandardBorelSpace (E s)] (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) :
    IsHSufficient (markovLaws p) (markovTailField E) ∧
      ∀ sn : ℕ → S, Antitone sn → IsCofinalSequence (L := OrderDual S) sn →
        ∃ piN : ℕ → MarkovKernel (ProcessPath E),
          (∀ n, IsSplicingKernel p (sn n) (piN n)) ∧
          IsAsymptoticallyHSufficient (markovLaws p) piN :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.markov_openEndpoint_hsufficient_provider p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
