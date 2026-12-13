module

public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovTailField
public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsMarkovSpecification
public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ProcessPathIsBSpace
public import ExtremeDecomposition.Provider.Spec.Specification.SpecificationTailIsHSufficientAndAsymptoticallyHSufficient

/-!
The countable open-endpoint case of Dynkin Theorem 9.1, obtained from the
Markov specification and Theorem 5.1 in reverse time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 9.1: when the countable time set has no least time, its
past tail is H-sufficient, and splicing along every antitone coinitial
sequence is asymptotically H-sufficient. -/
theorem markov_openEndpoint_hsufficient_provider {S : Type*} [LinearOrder S] [Countable S]
    [Nonempty S] [NoMinOrder S] {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    [∀ s, StandardBorelSpace (E s)] (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) :
    IsHSufficient (markovLaws p) (markovTailField E) ∧
      ∀ sn : ℕ → S, Antitone sn → IsCofinalSequence (L := OrderDual S) sn →
        ∃ piN : ℕ → MarkovKernel (ProcessPath E),
          (∀ n, IsSplicingKernel p (sn n) (piN n)) ∧
          IsAsymptoticallyHSufficient (markovLaws p) piN := by
  -- Countability and nonemptiness give a cofinal sequence in reverse time.
  obtain ⟨sn₀, hsurj⟩ := exists_surjective_nat S
  have hcofinal : IsCofinalSequence (L := OrderDual S) sn₀ := by
    intro s
    obtain ⟨n, hn⟩ := hsurj s
    exact ⟨n, le_of_eq hn.symm⟩
  -- The kernels (9.3) form the Markov specification of §9.1.
  obtain ⟨spec, hspec, hlaws⟩ := exists_markovSpecification_provider p hp
  -- With no least time, the inclusive and strict raw past intersections agree.
  have htail : spec.tailField = markovTailField E := by
    have hfields : spec.tailField = ⨅ s : S, pastLE E s := by
      exact iInf_congr fun s => (hspec s).1
    rw [hfields]
    apply le_antisymm
    · refine le_iInf fun s => ?_
      obtain ⟨r, hrs⟩ := exists_lt s
      refine (iInf_le (fun t => pastLE E t) r).trans ?_
      refine iSup_le fun t => ?_
      exact le_iSup_of_le ⟨t.val, t.property.trans_lt hrs⟩ le_rfl
    · refine le_iInf fun s => (iInf_le (fun t => pastLT E t) s).trans ?_
      refine iSup_le fun t => ?_
      exact le_iSup_of_le ⟨t.val, le_of_lt t.property⟩ le_rfl
  -- The countable path space is a B-space, so Theorem 5.1 applies.
  have hBSpace : IsBSpace (ProcessPath E) := processPath_isBSpace_provider E
  obtain ⟨hfield, hsequence⟩ :=
    spec.tail_isHSufficient_and_asymptoticallyHSufficient_provider hBSpace ⟨sn₀, hcofinal⟩
  constructor
  · rw [hlaws, ← htail]
    exact hfield
  · -- Antitone times are monotone specification indices in the reverse order.
    intro sn hanti hcoinitial
    refine ⟨fun n => spec.kernel (sn n), fun n => (hspec (sn n)).2, ?_⟩
    rw [hlaws]
    exact hsequence sn hanti hcoinitial

end ExtremeDecomposition

end
