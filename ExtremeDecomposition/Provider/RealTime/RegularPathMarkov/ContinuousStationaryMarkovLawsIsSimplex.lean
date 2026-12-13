module

public import ExtremeDecomposition.Proofs.ContinuousStationarySupportFace
public import ExtremeDecomposition.Proofs.ProbabilityOneFace
public import ExtremeDecomposition.Proofs.ConvexIsomorphismTransport
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLawsIsSimplex

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

/-- The Q2 regular-path consequence of Dynkin §12.2: continuous stationary
Markov laws form a simplex by restriction to the continuous rational support face. -/
theorem continuousStationaryMarkovLaws_isSimplex_provider {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p) :
    IsSimplex (continuousStationaryMarkovLaws p) := by
  let D := rationalSkeleton ⁻¹' Set.range (continuousPathSkeleton (E := E))
  -- The Borel rational image defines a measurable event on raw paths.
  have hD : MeasurableSet D :=
    rationalSkeleton_measurable_provider
      (continuousPathSkeleton_measurableEmbedding (E := E)).measurableSet_range
  -- The raw simplex restricts to its probability-one support face.
  have hface := (probabilityOne_face_extreme_simplex
    (realTimeStationaryMarkovLaws p) D hD).2
    (realTimeStationaryMarkovLaws_isSimplex_provider p hp)
  have hmap (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E))) :
      (P.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
        (Set.range (continuousPathSkeleton (E := E))) = (P : Measure _) D := by
    exact Measure.map_apply rationalSkeleton_measurable_provider
      (continuousPathSkeleton_measurableEmbedding (E := E)).measurableSet_range
  -- The continuous-law isomorphism transports this face simplex back to continuous paths.
  obtain ⟨T, hT, _⟩ := exists_continuous_rationalSupportFace_isomorphism p hp
  apply (extreme_and_simplex_iff_of_convexMeasurableIsomorphism_provider _ _ T hT).2.mpr
  simpa only [hmap] using hface

end ExtremeDecomposition

end
