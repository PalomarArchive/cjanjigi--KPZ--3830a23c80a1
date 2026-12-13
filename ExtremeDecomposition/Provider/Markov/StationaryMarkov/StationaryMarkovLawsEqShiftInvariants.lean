module

public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryMarkovLaws
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.IntegerShiftMeasurable
public import ExtremeDecomposition.Provider.Shift.Shift.IsInvariantMeasureShiftKernelIffMeasurePreserving

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Stationary discrete Markov laws are exactly the Markov laws invariant under
one unit shift (Dynkin §12.1). -/
theorem stationaryMarkovLaws_eq_shift_invariants_provider {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) :
    stationaryMarkovLaws p = markovLaws (discreteTransitions p) ∩
      invariantMeasures (shiftKernel (integerShift 1) (by
        exact Measurable.of_eval fun s => measurable_pi_apply (s + 1))) := by
  -- Translate deterministic-kernel invariance into preservation by the unit shift.
  have hunit (P : ProbabilityMeasure (ℤ → E)) :=
    isInvariantMeasure_shiftKernel_iff_measurePreserving_provider
      (integerShift 1) (integerShift_measurable_provider 1) P
  have hcomp (a b : ℤ) :
      (integerShift a : (ℤ → E) → (ℤ → E)) ∘ integerShift b = integerShift (a + b) := by
    funext ω s
    simp only [Function.comp_apply, integerShift, add_assoc]
  have hzero : (integerShift 0 : (ℤ → E) → (ℤ → E)) = id := by
    funext ω s
    exact congrArg ω (add_zero s)
  ext P
  change (P ∈ markovLaws (discreteTransitions p) ∧ ∀ k : ℤ,
    MeasurePreserving (integerShift k) (P : Measure (ℤ → E)) (P : Measure (ℤ → E))) ↔
    P ∈ markovLaws (discreteTransitions p) ∧ IsInvariantMeasure _ P
  constructor
  · rintro ⟨hP, hshift⟩
    exact ⟨hP, (hunit P).2 (hshift 1)⟩
  · rintro ⟨hP, hinv⟩
    have hone := (hunit P).1 hinv
    -- The inverse shift preserves the law since its composition with θ₁ is identity.
    have hid : MeasurePreserving
        ((integerShift (-1) : (ℤ → E) → (ℤ → E)) ∘ integerShift 1)
        (P : Measure (ℤ → E)) (P : Measure (ℤ → E)) := by
      simpa only [hcomp, neg_add_cancel, hzero] using
        (MeasurePreserving.id (P : Measure (ℤ → E)))
    have hneg := hid.map_of_comp (integerShift_measurable_provider (-1))
      (integerShift_measurable_provider 1)
    rw [hone.map_eq] at hneg
    -- Iterate θ₁ in positive time and its inverse in negative time.
    refine ⟨hP, fun k => Int.induction_on k ?_ ?_ ?_⟩
    · simpa only [hzero] using (MeasurePreserving.id (P : Measure (ℤ → E)))
    · intro n hn
      simpa only [hcomp] using hn.comp hone
    · intro n hn
      simpa only [hcomp, sub_eq_add_neg] using hn.comp hneg

end ExtremeDecomposition

end
