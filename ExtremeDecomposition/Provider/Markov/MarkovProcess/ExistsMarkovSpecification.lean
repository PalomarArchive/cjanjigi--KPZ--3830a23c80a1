module

public import ExtremeDecomposition.Frozen.Spec.Specification.Specification
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsUniqueSplicingKernel
public import ExtremeDecomposition.Proofs.SplicingPastAction
public import ExtremeDecomposition.Proofs.SplicingAbsorption
public import ExtremeDecomposition.Proofs.SplicingConditionalLaw

/-!
The specification obtained by splicing Markov futures onto the past, following
Dynkin §9.1, (9.3)–(9.4), with reverse time as the directed index order.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin §9.1, after (9.3)–(9.4): the splicing kernels form a specification
whose Gibbs states are exactly the laws with the given Markov transitions. -/
theorem exists_markovSpecification_provider {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    [∀ s, StandardBorelSpace (E s)] (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) :
    ∃ spec : Specification (OrderDual S) (ProcessPath E),
      (∀ s : S, spec.field s = pastLE E s ∧ IsSplicingKernel p s (spec.kernel s)) ∧
      markovLaws p = spec.gibbsStates := by
  classical
  -- Choose the unique kernels characterized by the splicing formula (9.3).
  let pi (s : S) := (existsUnique_splicingKernel_provider p hp s).choose
  have hpi (s : S) : IsSplicingKernel p s (pi s) :=
    (existsUnique_splicingKernel_provider p hp s).choose_spec.1
  -- Coordinate fields increase with the cutoff, hence decrease in reverse time (A).
  have hpast (s : S) : pastLE E s ≤ (inferInstance : MeasurableSpace (ProcessPath E)) :=
    iSup_le fun t => (measurable_pi_apply t.val).comap_le
  have hmono {r s : S} (hrs : r ≤ s) : pastLE E r ≤ pastLE E s := by
    refine iSup_le fun t => ?_
    exact le_iSup_of_le ⟨t.val, t.property.trans hrs⟩ le_rfl
  -- The measurable future kernel gives past-measurable outputs and fixes past tests (C–D).
  have haction (s : S) :
      (∀ f : ProcessPath E → ℝ, IsBoundedMeasurable inferInstance f →
        ∃ Pf, KernelActsOnFunction (pi s) f Pf ∧ IsBoundedMeasurable (pastLE E s) Pf) ∧
      (∀ f : ProcessPath E → ℝ, IsBoundedMeasurable (pastLE E s) f →
        KernelActsOnFunction (pi s) f f) := by
    obtain ⟨Q, hQ, _⟩ := existsUnique_futureLawKernel_provider p hp s
    exact splicing_action_on_past p s (pi s) (hpi s) Q.val
      (fun x => ⟨⟨Q.val x, Q.property.isProbabilityMeasure x⟩, hQ x, rfl⟩)
      (existsUnique_futureLaw_provider p hp s)
  -- Absorption supplies B, including equal cutoffs as required by DY-E34.
  let spec : Specification (OrderDual S) (ProcessPath E) :=
    { directed := inferInstance
      field := fun s => pastLE E s
      field_le := hpast
      kernel := pi
      decreasing := fun _ _ hrs => hmono hrs
      absorption := fun s r hrs => splicing_absorption p hp r s hrs
        (pi r) (pi s) (hpi r) (hpi s)
      output_measurable := fun s => (haction s).1
      identity_on_field := fun s => (haction s).2 }
  refine ⟨spec, fun s => ⟨rfl, hpi s⟩, ?_⟩
  -- Formula (9.4) is equivalent to the Gibbs conditional equations for these kernels.
  ext P
  rw [markovLaws_iff_splicing_statistics p hp pi hpi P]
  change (∀ s : S, IsSufficientStatisticFor ({P} : Set (ProbabilityMeasure _))
    (pastLE E s) (pi s)) ↔ IsGibbsState spec P
  constructor
  · intro hstat f hf s
    obtain ⟨Pf, hPf, hcond⟩ := (hstat s).2 f hf
    exact ⟨Pf, hPf, hcond P (Set.mem_singleton P)⟩
  · intro hG s
    refine ⟨hpast s, fun f hf => ?_⟩
    obtain ⟨Pf, hPf, hint, hcond⟩ := hG f hf s
    refine ⟨Pf, hPf, ?_⟩
    intro R hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    exact ⟨hint, hcond⟩

end ExtremeDecomposition

end
