module

public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.ExistsStationaryMarkovIsomorphism
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryMarkovInvariantTailIsHSufficient
public import ExtremeDecomposition.Provider.Core.Decomposition.IsExtremePointIffIsTrivialOn
public import ExtremeDecomposition.Provider.Shift.ShiftDecomposition.IsTrivialOnInvariantsIffPreErgodic
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceIsSeparableClass
public import ExtremeDecomposition.Proofs.ConvexIsomorphismTransport
public import ExtremeDecomposition.Proofs.InvariantPastTailVersions

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

private theorem measure_eq_of_equivalent {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {A B : Set Ω} (h : ArePEquivalent P A B) :
    (P : Measure Ω) A = (P : Measure Ω) B := by
  have hae : A =ᵐ[(P : Measure Ω)] B := by
    filter_upwards [h.2.2] with x hx
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp_all
  exact measure_congr hae

/-- Dynkin §12.2, using Theorems 3.1 and 12.1: a stationary distribution
is extreme exactly when its stationary Markov realization is ergodic. -/
theorem stationaryDistribution_isExtremePoint_iff_ergodic_provider {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : MarkovKernel E)
    (ν : stationaryDistributions p) (P : ProbabilityMeasure (ℤ → E))
    (hP : IsStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (stationaryDistributions p) ν.val ↔
      Ergodic (integerShift 1) (P : Measure (ℤ → E)) := by
  -- The unique constant-entrance law identifies the supplied realization with the image.
  obtain ⟨T, hT, hTlaw⟩ := exists_stationaryMarkov_isomorphism_provider p
  have himage : (T ν).val = P :=
    (existsUnique_stationaryMarkovLaw_provider p ν).unique (hTlaw ν) hP
  have hext : IsExtremePoint (stationaryDistributions p) ν.val ↔
      IsExtremePoint (stationaryMarkovLaws p) P := by
    rw [← himage]
    exact (extreme_and_simplex_iff_of_convexMeasurableIsomorphism_provider
      _ _ T hT).1 ν
  -- Theorem 3.1 applies to the H-sufficient invariant past tail of Theorem 12.1.
  obtain ⟨C, hcount, hmeas, hsep⟩ :=
    (processPath_isBSpace_provider (fun _ : ℤ => E)).isSeparableClass_provider
  have hseparable : IsSeparableClass (stationaryMarkovLaws p) :=
    ⟨C, hcount, hmeas, fun Q _ R _ h => hsep Q (mem_univ Q) R (mem_univ R) h⟩
  have htail := isExtremePoint_iff_isTrivialOn_provider _ _ hseparable
    (stationaryMarkov_invariantTail_isHSufficient_provider p) P hP.1
  -- Equivalent events have equal mass, so triviality transfers law by law.
  have heq := invariants_equivalent_stationaryInvariantTail P hP.1.2
  have hfields : IsTrivialOn P (stationaryInvariantTailField E) ↔
      IsTrivialOn P (MeasurableSpace.invariants (integerShift 1)) := by
    constructor
    · intro h
      refine ⟨heq.1, ?_⟩
      intro A hA
      obtain ⟨B, hB, hAB⟩ := (heq.2.2 P (mem_singleton P)).1 A hA
      rw [measure_eq_of_equivalent P hAB]
      exact h.2 B hB
    · intro h
      refine ⟨heq.2.1, ?_⟩
      intro B hB
      obtain ⟨A, hA, hAB⟩ := (heq.2.2 P (mem_singleton P)).2 B hB
      rw [← measure_eq_of_equivalent P hAB]
      exact h.2 A hA
  -- The invariant-field adapter gives pre-ergodicity; stationarity supplies preservation.
  have hpre := isTrivialOn_invariants_iff_preErgodic_provider (integerShift 1) P
  have hergodic : PreErgodic (integerShift 1) (P : Measure (ℤ → E)) ↔
      Ergodic (integerShift 1) (P : Measure (ℤ → E)) :=
    ⟨fun h => ⟨hP.1.2 1, h⟩, fun h => h.toPreErgodic⟩
  exact hext.trans (htail.trans (hfields.trans (hpre.trans hergodic)))

end ExtremeDecomposition

end
