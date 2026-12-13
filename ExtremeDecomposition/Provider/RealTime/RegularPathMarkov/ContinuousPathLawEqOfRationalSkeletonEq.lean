module

public import ExtremeDecomposition.Proofs.ContinuousRationalEmbedding

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

/-- Continuous-path probability laws are determined by their rational observations,
as in the Q2 continuous-path consequence of Dynkin §9.2. -/
theorem continuousPathLaw_eq_of_rationalSkeleton_eq_provider {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (P Q : ProbabilityMeasure (ContinuousMarkovPath E))
    (hPQ : P.map continuousPathSkeleton = Q.map continuousPathSkeleton) : P = Q := by
  -- Rational observations give a Borel embedding of the continuous path space.
  have h_embedding := continuousPathSkeleton_measurableEmbedding (E := E)
  -- Equality of the skeleton laws therefore identifies the original measures.
  have h_map : (P : Measure (ContinuousMarkovPath E)).map continuousPathSkeleton =
      (Q : Measure (ContinuousMarkovPath E)).map continuousPathSkeleton := by
    exact congrArg
      (fun R : ProbabilityMeasure (ProcessPath (fun _ : ℚ => E)) =>
        (R : Measure (ProcessPath (fun _ : ℚ => E)))) hPQ
  exact Subtype.ext (h_embedding.map_injective h_map)

end ExtremeDecomposition

end
