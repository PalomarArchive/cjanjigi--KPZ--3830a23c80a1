module

public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousStationaryMarkovMeasures
public import ExtremeDecomposition.Proofs.ContinuousRationalEmbedding
public import ExtremeDecomposition.Proofs.BinaryBarycentricExtremality
public import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLawsIsSimplex
public import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLawIsExtremePointIffErgodic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

/-- Dynkin §12.2, with the Q2 continuous-path repair: binary extremality of a
stationary continuous Markov law is equivalent to ergodicity of its shift flow. -/
theorem continuousStationaryMarkovLaw_binary_extreme_iff_ergodic_provider {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (P : continuousStationaryMarkovLaws p) :
    (P.val : Measure (ContinuousMarkovPath E)) ∈
      Set.extremePoints ℝ≥0∞ (continuousStationaryMarkovMeasures p) ↔
        IsErgodicRealFlow continuousPathShift P.val := by
  -- Rational coding transfers countable generation to the continuous path space.
  have hcode := (continuousPathSkeleton_measurableEmbedding (E := E)).comap_eq
  have hcount : MeasurableSpace.CountablyGenerated (ContinuousMarkovPath E) := by
    rw [← hcode]
    exact MeasurableSpace.CountablyGenerated.comap _
  let := hcount
  -- Simplex convexity identifies binary extremality with Dynkin's barycentric notion.
  have hbinary := isExtremePoint_iff_binary_of_convexClass
    (continuousStationaryMarkovLaws p)
    (continuousStationaryMarkovLaws_isSimplex_provider p hp).1 P.val
  -- The continuous-path version of §12.2 identifies extreme laws with ergodic laws.
  exact hbinary.symm.trans
    (continuousStationaryMarkovLaw_isExtremePoint_iff_ergodic_provider p hp P)

end ExtremeDecomposition

end
