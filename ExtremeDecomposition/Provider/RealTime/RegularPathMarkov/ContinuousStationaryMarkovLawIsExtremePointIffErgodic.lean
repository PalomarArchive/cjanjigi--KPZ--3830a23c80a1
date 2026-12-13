module

public import ExtremeDecomposition.Proofs.ContinuousStationarySupportFace
public import ExtremeDecomposition.Proofs.ProbabilityOneFace
public import ExtremeDecomposition.Proofs.ConvexIsomorphismTransport
public import ExtremeDecomposition.Proofs.ContinuousRawFlowErgodicity
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLawIsExtremePointIffErgodic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

/-- Dynkin Theorem 12.1 and §12.2, with the Q2 continuous-path repair:
a stationary continuous-path Markov law is extreme exactly when its shift flow
is ergodic. The continuous laws identify with the raw rational-support face. -/
theorem continuousStationaryMarkovLaw_isExtremePoint_iff_ergodic_provider {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (P : continuousStationaryMarkovLaws p) :
    IsExtremePoint (continuousStationaryMarkovLaws p) P.val ↔
      IsErgodicRealFlow continuousPathShift P.val := by
  let D : Set (ProcessPath (fun _ : ℝ => E)) :=
    rationalSkeleton ⁻¹' Set.range (continuousPathSkeleton (E := E))
  let F := {R ∈ realTimeStationaryMarkovLaws p |
    (R.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
      (Set.range (continuousPathSkeleton (E := E))) = 1}
  -- The rational coding makes the support event measurable (Q2).
  have hD : MeasurableSet D := rationalSkeleton_measurable_provider
    (continuousPathSkeleton_measurableEmbedding.measurableSet_range)
  have hface : F = {R ∈ realTimeStationaryMarkovLaws p | (R : Measure _) D = 1} := by
    ext R
    change (R ∈ realTimeStationaryMarkovLaws p ∧
      (R.map rationalSkeleton : Measure _) (Set.range (continuousPathSkeleton (E := E))) = 1) ↔
      (R ∈ realTimeStationaryMarkovLaws p ∧ (R : Measure _) D = 1)
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply rationalSkeleton_measurable_provider
        continuousPathSkeleton_measurableEmbedding.measurableSet_range]
  -- Transport extremality from continuous laws to their raw support face.
  obtain ⟨T, hT, hmap⟩ := exists_continuous_rationalSupportFace_isomorphism p hp
  have htransport :=
    (extreme_and_simplex_iff_of_convexMeasurableIsomorphism_provider
      (continuousStationaryMarkovLaws p) F T hT).1 P
  -- A probability-one face has the same extreme points as the raw class.
  have hextreme : IsExtremePoint F (T P).val ↔
      IsExtremePoint (realTimeStationaryMarkovLaws p) (T P).val := by
    have h := (probabilityOne_face_extreme_simplex
      (realTimeStationaryMarkovLaws p) D hD).1 (T P).val
    rw [← hface] at h
    exact h (T P).property
  -- Apply Theorem 12.1 on raw paths and compare the two shift flows.
  have hraw := realTimeStationaryMarkovLaw_isExtremePoint_iff_ergodic_provider
    p hp ⟨(T P).val, (T P).property.1⟩
  have hflow : IsErgodicRealFlow realTimeShift (T P).val ↔
      IsErgodicRealFlow continuousPathShift P.val := by
    rw [hmap P]
    exact (continuousFlow_ergodic_iff_raw P.val).symm
  exact htransport.trans (hextreme.trans (hraw.trans hflow))

end ExtremeDecomposition

end
