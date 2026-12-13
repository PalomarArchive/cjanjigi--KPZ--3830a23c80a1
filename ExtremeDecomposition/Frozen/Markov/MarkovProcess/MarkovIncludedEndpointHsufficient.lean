-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatisticFor
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsHSufficientStatistic
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessCoordinate
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsSplicingKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
import ExtremeDecomposition.Provider.Markov.MarkovProcess.MarkovIncludedEndpointHsufficient

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem markov_includedEndpoint_hsufficient {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (r : S) (hr : IsLeast Set.univ r) :
    ∃ piR : MarkovKernel (ProcessPath E), IsSplicingKernel p r piR ∧
      IsHSufficientStatistic (markovLaws p) piR ∧
      IsSufficientStatisticFor (markovLaws p)
        (MeasurableSpace.comap (processCoordinate r) inferInstance) piR ∧
      IsHSufficient (markovLaws p) (MeasurableSpace.comap (processCoordinate r) inferInstance) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.markov_includedEndpoint_hsufficient_provider p hp r hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
