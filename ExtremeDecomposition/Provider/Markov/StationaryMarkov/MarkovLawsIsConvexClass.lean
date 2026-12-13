module

public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsConvexClass
public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsMarkovSpecification
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.DiscreteTransitionsIsMarkovTransitionFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 12.1, discrete case, with DY-E27: the class of laws with
prescribed Markov transitions is closed under probability barycentres. -/
theorem markovLaws_isConvexClass_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    IsConvexClass (markovLaws (discreteTransitions p)) := by
  -- The specification from §9.1 has exactly the prescribed Markov laws as Gibbs states.
  obtain ⟨spec, _, hlaws⟩ := exists_markovSpecification_provider
    (discreteTransitions p) (discreteTransitions_isMarkovTransitionFunction_provider p)
  -- Gibbs barycentre closure supplies the closure required by DY-E27.
  rw [hlaws]
  exact Specification.gibbsStates_isConvexClass_provider spec

end ExtremeDecomposition

end
