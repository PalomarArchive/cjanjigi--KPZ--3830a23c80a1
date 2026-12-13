module

public import ExtremeDecomposition.Proofs.MarkovCylinderFormula
public import ExtremeDecomposition.Proofs.MarkovCylinderCheck
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.IntegerShiftMeasurable
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.DiscreteTransitionsIsMarkovTransitionFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

private theorem cylinderKernel_translate {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) (k : ℤ) (A : ℤ → Set E)
    (hA : ∀ s, MeasurableSet (A s)) (t : ℤ) (ts : List ℤ)
    (ht : (t :: ts).IsChain (· < ·))
    (htr : ((t + k) :: ts.map (fun s => s + k)).IsChain (· < ·)) :
    cylinderKernel (discreteTransitions p) (fun s => A (s - k))
        (fun s => hA (s - k)) (t + k) (ts.map (fun s => s + k)) htr =
      cylinderKernel (discreteTransitions p) A hA t ts ht := by
  induction ts generalizing t with
  | nil => rfl
  | cons u ts ih =>
    -- Translation preserves each successive time gap and its event.
    have htr' : ((t + k) :: (u + k) :: ts.map (fun s => s + k)).IsChain (· < ·) := htr
    change cylinderKernel (discreteTransitions p) (fun s => A (s - k))
        (fun s => hA (s - k)) (u + k) (ts.map (fun s => s + k)) htr'.tail ∘ₖ
        (discreteTransitions p (t + k) (u + k) htr'.rel).restrict (hA (u + k - k)) =
      cylinderKernel (discreteTransitions p) A hA u ts ht.tail ∘ₖ
        (discreteTransitions p t u ht.rel).restrict (hA u)
    exact congrArg₂ (fun (q : Kernel E PUnit) (r : Kernel E E) => q ∘ₖ r)
      (ih u ht.tail htr'.tail)
      (by simp only [discreteTransitions, add_sub_add_right_eq_sub, add_sub_cancel_right])

/-- Integer translation preserves the class of Markov laws with the fixed
transition kernel, as used in Dynkin §12.1, Theorem 12.1. -/
theorem markovLaws_integerShift_stable_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) (k : ℤ) :
    ∀ P ∈ markovLaws (discreteTransitions p),
      P.map (integerShift k) ∈ markovLaws (discreteTransitions p) := by
  intro P hP
  -- Check the translated law on the ordered cylinders of (9.2)–(9.4).
  apply mem_markovLaws_of_ordered_cylinders (discreteTransitions p)
    (discreteTransitions_isMarkovTransitionFunction_provider p)
  intro t ts ht A hA
  have htr : ((t + k) :: ts.map (fun s => s + k)).IsChain (· < ·) :=
    List.isChain_cons_map_of_isChain_cons (fun s => s + k)
      (fun _ _ h => by omega) ht
  have hformula := markovLaw_ordered_cylinder (discreteTransitions p) P hP
    (t + k) (ts.map (fun s => s + k)) htr
    (fun s => A (s - k)) (fun s => hA (s - k))
  -- The translated kernel product has exactly the original time gaps.
  have hkernel := cylinderKernel_translate p k A hA t ts ht htr
  refine ⟨(cylinderKernel (discreteTransitions p) A hA t ts ht).measurable_coe
    MeasurableSet.univ, ?_⟩
  -- Pulling a cylinder back by the shift translates all of its times.
  have hmeas : MeasurableSet {ω : ℤ → E | ∀ s ∈ t :: ts, ω s ∈ A s} :=
    MeasurableSet.pi (t :: ts).finite_toSet.countable (fun s _ => hA s)
  have hpre : integerShift k ⁻¹' {ω : ℤ → E | ∀ s ∈ t :: ts, ω s ∈ A s} =
      {ω | ∀ s ∈ (t + k) :: ts.map (fun s => s + k), ω s ∈ A (s - k)} := by
    ext ω
    change (∀ s ∈ t :: ts, ω (s + k) ∈ A s) ↔
      (∀ s ∈ (t + k) :: ts.map (fun s => s + k), ω s ∈ A (s - k))
    simp only [List.mem_cons, forall_eq_or_imp, List.forall_mem_map, add_sub_cancel_right]
  -- The first marginal is translated by the same amount.
  have hmarg :
      ((P.map (integerShift k)).map (processCoordinate t) : Measure E) =
        (P.map (processCoordinate (t + k)) : Measure E) := by
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map
      (show Measurable (processCoordinate (E := fun _ : ℤ => E) t) from
        measurable_pi_apply t) (integerShift_measurable_provider k)]
    rfl
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (integerShift_measurable_provider k) hmeas, hpre, hformula.2]
  rw [hkernel, add_sub_cancel_right, hmarg]

end ExtremeDecomposition

end
