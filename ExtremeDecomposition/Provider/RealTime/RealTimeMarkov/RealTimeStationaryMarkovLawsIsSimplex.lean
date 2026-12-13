module

public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionOfHsufficient
public import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalTimeInvariantTailIsHSufficient
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.ExistsRealTimeRationalSkeletonIsomorphism
public import ExtremeDecomposition.Proofs.RationalStationaryClassClosure
public import ExtremeDecomposition.Proofs.ConvexIsomorphismTransport

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 12.1 and §12.2: stationary real-time Markov laws form a
simplex, by decomposition on rational paths and the skeleton isomorphism. -/
theorem realTimeStationaryMarkovLaws_isSimplex_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    IsSimplex (realTimeStationaryMarkovLaws p) := by
  -- Section 3.1 supplies a countable separator on the rational product space.
  have hsep : IsSeparableClass (rationalTimeStationaryMarkovLaws p) := by
    obtain ⟨C, hcount, hmeas, hseparates⟩ :=
      all_probabilities_isSeparableClass_provider (Ω := ℚ → E)
    exact ⟨C, hcount, hmeas, fun P _ R _ h =>
      hseparates P (mem_univ P) R (mem_univ R) h⟩
  -- Theorem 12.1 supplies H-sufficiency, and DY-E27 supplies convexity.
  have hsuff := rationalTime_invariantTail_isHSufficient_provider p hp
  have hconvex := (rationalTimeStationaryMarkovLaws_convex_measurable p
    (rationalTimeTransitions_isMarkovTransitionFunction_provider p hp)).1
  -- Theorem 3.1 gives unique extreme representations on rational paths.
  have hsimplex : IsSimplex (rationalTimeStationaryMarkovLaws p) :=
    (decomposition_of_hsufficient_provider _ _ hsep hsuff).2.2 hconvex
  -- Section 12.2 transports the simplex through the rational skeleton isomorphism.
  obtain ⟨T, hT, _⟩ := exists_realTime_rationalSkeleton_isomorphism_provider p hp
  exact (extreme_and_simplex_iff_of_convexMeasurableIsomorphism_provider _ _ T hT).2.mpr
    hsimplex

end ExtremeDecomposition

end
