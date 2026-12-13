module

public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.ExistsRealTimeStationaryMarkovIsomorphism
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLawIsExtremePointIffErgodic
public import ExtremeDecomposition.Proofs.ConvexIsomorphismTransport

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

/-- Dynkin §12.2: a stationary state distribution is extreme exactly when its
stationary Markov realization has an ergodic real shift flow. -/
theorem realTimeStationaryDistribution_isExtremePoint_iff_ergodic_provider {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (ν : realTimeStationaryDistributions p)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : IsRealTimeStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (realTimeStationaryDistributions p) ν.val ↔
      IsErgodicRealFlow realTimeShift P := by
  -- The constant entrance law identifies the supplied realization uniquely.
  obtain ⟨T, hT, hlaw⟩ := exists_realTimeStationaryMarkov_isomorphism_provider p hp
  have hident : (T ν).val = P :=
    (existsUnique_realTimeStationaryMarkovLaw_provider p hp ν).unique (hlaw ν) hP
  -- Dynkin's §12.2 isomorphism transports extreme points to path laws.
  have hext :=
    (extreme_and_simplex_iff_of_convexMeasurableIsomorphism_provider _ _ T hT).1 ν
  -- Apply the stationary path-law criterion to this same realization.
  have hergodic := realTimeStationaryMarkovLaw_isExtremePoint_iff_ergodic_provider
    p hp (T ν)
  rw [hident] at hext hergodic
  exact hext.trans hergodic

end ExtremeDecomposition

end
