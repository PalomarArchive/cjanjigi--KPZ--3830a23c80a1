module

public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributionMeasures
public import ExtremeDecomposition.Proofs.InvariantBarycentres
public import ExtremeDecomposition.Proofs.BinaryBarycentricExtremality

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

/-- For the stationary distributions of Dynkin §12.2, barycentric extremality
agrees with extremality under binary mixtures of the underlying measures. -/
theorem realTimeStationaryDistribution_isExtremePoint_iff_binary_provider {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (ν : ProbabilityMeasure E) :
    IsExtremePoint (realTimeStationaryDistributions p) ν ↔
      (ν : Measure E) ∈ Set.extremePoints ℝ≥0∞ (realTimeStationaryDistributionMeasures p) := by
  have _hsemigroup := hp
  -- The stationary class of §12.2 is closed under the mixtures of §2.2.
  have hconvex : IsConvexClass (realTimeStationaryDistributions p) :=
    familyInvariantMeasures_isConvexClass p
  -- Apply the §2.1 comparison and identify the image in the measure space.
  exact isExtremePoint_iff_binary_of_convexClass
    (realTimeStationaryDistributions p) hconvex ν

end ExtremeDecomposition

end
