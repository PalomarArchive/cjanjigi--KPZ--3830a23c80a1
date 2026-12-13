module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryInvariantTailField
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryMarkovLaws
public import ExtremeDecomposition.Provider.Markov.MarkovProcess.MarkovOpenEndpointHsufficient
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.IntegerShiftMeasurable
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.MarkovLawsIntegerShiftStable
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.MarkovLawsIsConvexClass
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryTailFieldShiftStable
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryMarkovLawsEqShiftInvariants
public import ExtremeDecomposition.Provider.Shift.Shift.HsufficientInvariantsOfShiftStable

/-!
The discrete case of Dynkin Theorem 12.1, from the open-endpoint Markov
theorem and the shift-stable-field corollary to Lemma 6.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 12.1, discrete case: the shift-invariant past tail is
H-sufficient for stationary Markov laws with the prescribed transitions. -/
theorem stationaryMarkov_invariantTail_isHSufficient_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    IsHSufficient (stationaryMarkovLaws p) (stationaryInvariantTailField E) := by
  -- Shifting integer cutoffs identifies the inclusive and strict past tails.
  have htail : stationaryTailField E = markovTailField (fun _ : ℤ => E) := by
    apply le_antisymm
    · refine le_iInf fun s => ?_
      refine (iInf_le (fun t => pastLE (fun _ : ℤ => E) t) (s - 1)).trans ?_
      refine iSup_le fun t => ?_
      have ht : t.val < s := by
        have ht := t.property
        change t.val ≤ s - 1 at ht
        omega
      exact le_iSup_of_le ⟨t.val, ht⟩ le_rfl
    · refine le_iInf fun s => ?_
      refine (iInf_le (fun t => pastLT (fun _ : ℤ => E) t) s).trans ?_
      refine iSup_le fun t => ?_
      have ht : t.val ≤ s := le_of_lt t.property
      exact le_iSup_of_le ⟨t.val, ht⟩ le_rfl
  -- Theorem 9.1 at the open lower endpoint gives past-tail H-sufficiency.
  have hsuff : IsHSufficient (markovLaws (discreteTransitions p)) (stationaryTailField E) := by
    rw [htail]
    exact (markov_openEndpoint_hsufficient_provider (discreteTransitions p)
      (discreteTransitions_isMarkovTransitionFunction_provider p)).1
  -- The countable path space is a B-space and its past tail is a subfield.
  have hBSpace : IsBSpace (ℤ → E) := processPath_isBSpace_provider (fun _ : ℤ => E)
  have hsubfield : stationaryTailField E ≤ (inferInstance : MeasurableSpace (ℤ → E)) := by
    refine (iInf_le (fun s => pastLE (fun _ : ℤ => E) s) 0).trans ?_
    exact iSup_le fun t => (measurable_pi_apply t.val).comap_le
  -- Apply the corollary to Lemma 6.1 with shift stability and DY-E27 convexity.
  have hinvariant := hsufficient_invariants_of_shift_stable_provider hBSpace
    (integerShift 1) (integerShift_measurable_provider 1)
    (markovLaws (discreteTransitions p)) (stationaryTailField E) hsubfield
    (markovLaws_isConvexClass_provider p) (markovLaws_integerShift_stable_provider p 1)
    stationaryTailField_shift_stable_provider.1 hsuff
  -- Unit-shift invariant Markov laws are precisely the stationary Markov laws.
  rw [stationaryMarkovLaws_eq_shift_invariants_provider p]
  exact hinvariant

end ExtremeDecomposition

end
