module

public import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.IsContinuousStationaryMarkovLawToRealTime
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeStationaryDistributionIsExtremePointIffErgodic
public import ExtremeDecomposition.Proofs.ContinuousRawFlowErgodicity

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

/-- A stationary distribution is extreme exactly when its specified continuous
realization has an ergodic shift flow (Dynkin §12.2, Q2 regular-path corollary). -/
theorem stationaryDistribution_isExtremePoint_iff_continuousFlow_ergodic_provider {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (ν : realTimeStationaryDistributions p) (P : ProbabilityMeasure (ContinuousMarkovPath E))
    (hP : IsContinuousStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (realTimeStationaryDistributions p) ν.val ↔
      IsErgodicRealFlow continuousPathShift P := by
  -- Forget continuity while retaining the specified stationary distribution.
  have hraw := IsContinuousStationaryMarkovLaw.to_realTime_provider p ν.val P hP
  -- Apply Dynkin's §12.2 state-law criterion to this raw realization.
  have hstate := realTimeStationaryDistribution_isExtremePoint_iff_ergodic_provider
    p hp ν (P.map continuousPathToProduct) hraw
  -- The equivariant inclusion preserves and reflects flow ergodicity.
  have hflow := continuousFlow_ergodic_iff_raw P
  exact hstate.trans hflow.symm

end ExtremeDecomposition

end
