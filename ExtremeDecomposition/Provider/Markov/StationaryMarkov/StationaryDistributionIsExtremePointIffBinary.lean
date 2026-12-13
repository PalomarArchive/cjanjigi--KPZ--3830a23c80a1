module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributionMeasures
public import ExtremeDecomposition.Proofs.InvariantBarycentres
public import ExtremeDecomposition.Proofs.BinaryBarycentricExtremality

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- For the stationary distributions in Dynkin §12.2, barycentric extremality
is equivalent to extremality under binary mixtures of their underlying measures. -/
theorem stationaryDistribution_isExtremePoint_iff_binary_provider {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : MarkovKernel E)
    (ν : ProbabilityMeasure E) :
    IsExtremePoint (stationaryDistributions p) ν ↔
      (ν : Measure E) ∈ Set.extremePoints ℝ≥0∞ (stationaryDistributionMeasures p) := by
  -- Stationary distributions are the invariant class of the singleton kernel family.
  have hclass : familyInvariantMeasures (fun _ : Unit => p) =
      stationaryDistributions p := by
    ext R
    exact ⟨fun h => h (), fun h _ => h⟩
  -- Barycentre closure is the invariant-class closure of §2.2 and (3.17).
  have hconvex : IsConvexClass (stationaryDistributions p) := by
    rw [← hclass]
    exact familyInvariantMeasures_isConvexClass (fun _ : Unit => p)
  -- Standard Borel countable generation permits the §2.1 binary comparison.
  exact isExtremePoint_iff_binary_of_convexClass (stationaryDistributions p) hconvex ν

end ExtremeDecomposition

end
