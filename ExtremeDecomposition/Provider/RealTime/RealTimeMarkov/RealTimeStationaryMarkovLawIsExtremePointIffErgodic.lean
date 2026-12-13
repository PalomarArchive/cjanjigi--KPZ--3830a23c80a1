module

public import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass
public import ExtremeDecomposition.Provider.Core.Decomposition.IsExtremePointIffIsTrivialOn
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeInvariantTailIsHSufficient
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeAeInvariantHasCommonTailRepresentative
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsErgodicRealFlow

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 12.1 and §12.2, with the DY-A2 repair: a stationary
real-time Markov law is extreme exactly when its real shift flow is ergodic.
The common invariant past tail detects all almost surely invariant events. -/
theorem realTimeStationaryMarkovLaw_isExtremePoint_iff_ergodic_provider {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (P : realTimeStationaryMarkovLaws p) :
    IsExtremePoint (realTimeStationaryMarkovLaws p) P.val ↔
      IsErgodicRealFlow realTimeShift P.val := by
  -- Pull the countable rational separator back to raw paths (§3.1 and §12.2).
  obtain ⟨T, _, hskel⟩ := exists_realTime_rationalSkeleton_isomorphism_provider p hp
  obtain ⟨C, hcount, hmeas, hseparates⟩ :=
    all_probabilities_isSeparableClass_provider (Ω := ℚ → E)
  have hsep : IsSeparableClass (realTimeStationaryMarkovLaws p) := by
    refine ⟨(fun A => rationalSkeleton ⁻¹' A) '' C, hcount.image _, ?_, ?_⟩
    · rintro A ⟨B, hB, rfl⟩
      exact (hmeas B hB).preimage rationalSkeleton_measurable_provider
    · intro R hR S hS hagree
      have heq : (T ⟨R, hR⟩).val = (T ⟨S, hS⟩).val := by
        apply hseparates _ (mem_univ _) _ (mem_univ _)
        intro A hA
        rw [hskel, hskel, ProbabilityMeasure.toMeasure_map,
          ProbabilityMeasure.toMeasure_map,
          Measure.map_apply rationalSkeleton_measurable_provider (hmeas A hA),
          Measure.map_apply rationalSkeleton_measurable_provider (hmeas A hA)]
        exact hagree _ ⟨A, hA, rfl⟩
      exact congrArg Subtype.val (T.injective (Subtype.ext heq))
  -- Theorem 3.1 applies to the same common field supplied by Theorem 12.1.
  have hcriterion := isExtremePoint_iff_isTrivialOn_provider _ _ hsep
    (realTime_invariantTail_isHSufficient_provider p hp) P.val P.property
  rw [hcriterion]
  constructor
  · intro htrivial
    refine ⟨P.property.2, ?_⟩
    intro A hA hinv
    -- The approved representative theorem puts each invariant event in that field.
    obtain ⟨B, hB, hAB⟩ :=
      realTime_aeInvariant_has_commonTail_representative_provider p hp P.val
        P.property A ⟨hA, hinv⟩
    have hmass : (P.val : Measure _) A = (P.val : Measure _) B :=
      measure_congr (hAB.mono (fun _ h => propext h))
    rw [hmass]
    exact htrivial.2 B hB
  · intro hergodic
    -- Every common-tail event is ambient measurable and invariant under this law.
    refine ⟨inf_le_right.trans (fun A hA => hA.1), ?_⟩
    intro A hA
    exact hergodic.2 A hA.2.1 (hA.2.2 P.val P.property)

end ExtremeDecomposition

end
