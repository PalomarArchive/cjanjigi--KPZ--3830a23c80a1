module

public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeStationaryMarkovLaws
public import ExtremeDecomposition.Frozen.Core.SufficientField.FamilyInvariantMeasures
public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsMarkovSpecification
public import ExtremeDecomposition.Provider.Spec.Specification.IsGibbsStateIffForallIsInvariantMeasure
public import ExtremeDecomposition.Provider.Shift.Shift.IsInvariantMeasureShiftKernelIffMeasurePreserving

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin §§9.1 and 12.1: rational stationary Markov laws are precisely the
laws invariant under both the Markov specification and all rational shifts. -/
theorem exists_rational_stationary_invariant_family {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMarkovTransitionFunction (rationalTimeTransitions p)) :
    ∃ (spec : Specification (OrderDual ℚ) (ProcessPath (fun _ : ℚ => E)))
      (hθ : ∀ q : ℚ, Measurable (rationalTimeShift (E := E) q)),
      (∀ q : ℚ, spec.field (OrderDual.toDual q) = pastLE (fun _ : ℚ => E) q) ∧
      rationalTimeStationaryMarkovLaws p = familyInvariantMeasures
        (Sum.elim (fun q : ℚ => spec.kernel (OrderDual.toDual q))
          (fun q : ℚ => shiftKernel (rationalTimeShift q) (hθ q))) := by
  -- Section 9.1 identifies Markov laws with the Gibbs states of the past specification.
  obtain ⟨spec, hspec, hlaws⟩ :=
    exists_markovSpecification_provider (rationalTimeTransitions p) hp
  -- Each shift is measurable because each of its coordinates is a path coordinate.
  have hθ (q : ℚ) : Measurable (rationalTimeShift (E := E) q) :=
    Measurable.of_eval (fun s => measurable_pi_apply (s + q))
  refine ⟨spec, hθ, fun q => (hspec q).1, ?_⟩
  ext P
  -- The Gibbs criterion converts the Markov condition into specification invariance.
  have hmarkov : P ∈ markovLaws (rationalTimeTransitions p) ↔
      ∀ q : ℚ, IsInvariantMeasure (spec.kernel (OrderDual.toDual q)) P := by
    rw [hlaws]
    exact isGibbsState_iff_forall_isInvariantMeasure_provider spec P
  -- Section 12.1 adds preservation by every shift, encoded by deterministic kernels.
  change (P ∈ markovLaws (rationalTimeTransitions p) ∧
    ∀ q : ℚ, MeasurePreserving (rationalTimeShift q) (P : Measure (ℚ → E))
      (P : Measure (ℚ → E))) ↔ _
  constructor
  · rintro ⟨hP, hshift⟩ (q | q)
    · exact hmarkov.mp hP q
    · exact (isInvariantMeasure_shiftKernel_iff_measurePreserving_provider
        (rationalTimeShift q) (hθ q) P).mpr (hshift q)
  · intro hP
    refine ⟨hmarkov.mpr (fun q => hP (Sum.inl q)), fun q => ?_⟩
    exact (isInvariantMeasure_shiftKernel_iff_measurePreserving_provider
      (rationalTimeShift q) (hθ q) P).mp (hP (Sum.inr q))

end ExtremeDecomposition

end
