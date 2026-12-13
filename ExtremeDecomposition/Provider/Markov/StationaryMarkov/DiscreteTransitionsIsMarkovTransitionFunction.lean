module

public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.DiscreteTransitions
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.MarkovKernelPower

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- The integer-time powers of a Markov kernel form a Markov transition function,
as in Dynkin §12.1, satisfying the composition identity (9.1). -/
theorem discreteTransitions_isMarkovTransitionFunction_provider {E : Type*}
    [MeasurableSpace E] (p : MarkovKernel E) :
    IsMarkovTransitionFunction (discreteTransitions p) := by
  constructor
  · intro s t hst
    -- Every positive-time transition is a probability kernel.
    exact (markovKernelPower p (t - s).toNat).property
  · intro s t u hst htu
    -- The two nonnegative integer time gaps add to the full gap.
    have hgap : (u - s).toNat = (u - t).toNat + (t - s).toNat := by
      omega
    -- Kernel powers give the Chapman–Kolmogorov identity (9.1).
    change p.val ^ (u - s).toNat =
      (p.val ^ (u - t).toNat) ∘ₖ (p.val ^ (t - s).toNat)
    rw [hgap, Kernel.pow_add]

end ExtremeDecomposition

end
