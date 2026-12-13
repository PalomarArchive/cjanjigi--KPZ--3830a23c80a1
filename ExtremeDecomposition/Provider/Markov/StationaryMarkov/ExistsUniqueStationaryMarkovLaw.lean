module

public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IsStationaryMarkovLaw
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.DiscreteTransitionsIsMarkovTransitionFunction
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.IntegerShiftMeasurable
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.MemStationaryDistributionsIffAllPowers
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryMarkovLawCylinder
public import ExtremeDecomposition.Proofs.EntranceFiniteDimensions
public import ExtremeDecomposition.Proofs.MarkovCylinderCheck
public import ExtremeDecomposition.Proofs.OrderedCylinders
public import PathLaws.Extension.Provider.KolmogorovExtension

/-!
Dynkin §12.2: extend the constant entrance law by (10.1) with exit law one,
and identify stationarity and uniqueness on ordered cylinders.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

private theorem measurableSet_integer_rectangle {E : Type*} [MeasurableSpace E]
    (ts : List ℤ) (A : ℤ → Set E) (hA : ∀ s, MeasurableSet (A s)) :
    MeasurableSet {ω : ℤ → E | ∀ s ∈ ts, ω s ∈ A s} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun s => MeasurableSet.iInter (fun (_ : s ∈ ts) =>
    (hA s).preimage (measurable_pi_apply s)))

private theorem cylinderKernel_integer_translate {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) (k : ℤ) (A : ℤ → Set E)
    (hA : ∀ s, MeasurableSet (A s))
    (t : ℤ) (ts : List ℤ) (ht : (t :: ts).IsChain (· < ·))
    (hk : ((t + k) :: ts.map (fun s => s + k)).IsChain (· < ·)) :
    cylinderKernel (discreteTransitions p) (fun s => A (s - k))
      (fun s => hA (s - k)) (t + k) (ts.map (fun s => s + k)) hk =
      cylinderKernel (discreteTransitions p) A hA t ts ht := by
  induction ts generalizing t with
  | nil => rfl
  | cons s ts ih =>
    -- Translation preserves each time gap and each corresponding event.
    change cylinderKernel _ _ _ (s + k) (ts.map (fun r => r + k)) hk.tail ∘ₖ _ =
      cylinderKernel _ _ _ s ts ht.tail ∘ₖ _
    rw [ih s ht.tail hk.tail]
    simp only [discreteTransitions, add_sub_add_right_eq_sub, add_sub_cancel_right]

private theorem integerShift_preimage_rectangle {E : Type*}
    (k : ℤ) (ts : List ℤ) (A : ℤ → Set E) :
    integerShift k ⁻¹' {ω : ℤ → E | ∀ s ∈ ts, ω s ∈ A s} =
      {ω | ∀ s ∈ ts.map (fun r => r + k), ω s ∈ A (s - k)} := by
  ext ω
  change (∀ s ∈ ts, ω (s + k) ∈ A s) ↔
    ∀ s ∈ ts.map (fun r => r + k), ω s ∈ A (s - k)
  rw [List.forall_mem_map]
  simp only [add_sub_cancel_right]

/-- Dynkin §12.2: each stationary distribution determines exactly one stationary
Markov path law, by the constant entrance specialization of (10.1) with exit law one. -/
theorem existsUnique_stationaryMarkovLaw_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) (ν : stationaryDistributions p) :
    ∃! P : ProbabilityMeasure (ℤ → E), IsStationaryMarkovLaw p ν.val P := by
  classical
  have hp := discreteTransitions_isMarkovTransitionFunction_provider p
  -- Invariance under all powers makes the constant family an entrance law.
  have hentrance (s t : ℤ) (hst : s < t) :
      (ν.val : Measure E).bind (discreteTransitions p s t hst) = (ν.val : Measure E) := by
    have hinvariant :=
      (mem_stationaryDistributions_iff_all_powers_provider p ν.val).mp ν.property
        (t - s).toNat
    apply Measure.ext
    intro A hA
    rw [Measure.bind_apply hA (discreteTransitions p s t hst).measurable.aemeasurable]
    exact (hinvariant A hA).2.symm
  obtain ⟨F, hprob, hprojective, hfinite⟩ :=
    exists_entrance_projectiveFamily (discreteTransitions p) hp (fun _ => ν.val) hentrance
  let : ∀ J, IsProbabilityMeasure (F J) := hprob
  -- Extend the consistent finite-dimensional probabilities of (10.1).
  obtain ⟨μ, hμ, _⟩ := PathLaws.existsUnique_projective_limit_probability_measure_provider
    ℤ (fun _ => E) F hprojective
  let P : ProbabilityMeasure (ℤ → E) := ⟨μ, hμ.1⟩
  have hcylinder (t : ℤ) (ts : List ℤ) (ht : (t :: ts).IsChain (· < ·))
      (A : ℤ → Set E) (hA : ∀ s, MeasurableSet (A s)) :
      (P : Measure (ℤ → E)) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
        ∫⁻ x in A t, cylinderKernel (discreteTransitions p) A hA t ts ht x univ
          ∂(ν.val : Measure E) := by
    have hrect : MeasurableSet
        {x : (s : (t :: ts).toFinset) → E | ∀ s, x s ∈ A s.val} :=
      MeasurableSet.univ_pi' (fun s => hA s.val)
    have hevent : {ω : ℤ → E | ∀ s ∈ t :: ts, ω s ∈ A s} =
        cylinder (t :: ts).toFinset
          {x : (s : (t :: ts).toFinset) → E | ∀ s, x s ∈ A s.val} := by
      ext ω
      simp only [cylinder, mem_preimage, mem_ofPred_eq, List.mem_toFinset,
        Subtype.forall, Finset.restrict]
    rw [hevent]
    change μ (cylinder (t :: ts).toFinset
      {x : (s : (t :: ts).toFinset) → E | ∀ s, x s ∈ A s.val}) = _
    rw [hμ.2.measure_cylinder _ hrect]
    exact (hfinite t ts ht A hA).2
  -- Singleton cylinders recover the prescribed marginal at every time.
  have hmarginal (t : ℤ) : P.map (processCoordinate t) = ν.val := by
    apply Subtype.ext
    change (P.map (processCoordinate t) : Measure E) = (ν.val : Measure E)
    apply Measure.ext
    intro A hA
    rw [ProbabilityMeasure.map_apply' P
      (show Measurable (processCoordinate (E := fun _ : ℤ => E) t) from
        measurable_pi_apply t).aemeasurable hA]
    change (P : Measure (ℤ → E)) {ω | ω t ∈ A} = (ν.val : Measure E) A
    have hsingle := hcylinder t [] (List.isChain_singleton t) (fun _ => A) (fun _ => hA)
    simpa only [List.mem_singleton, forall_eq, cylinderKernel,
      Kernel.discard_apply, Measure.dirac_apply_of_mem (mem_univ _), lintegral_one,
      Measure.restrict_apply_univ]
      using hsingle
  -- The cylinder test gives the conditional Markov law (9.4).
  have hmarkov : P ∈ markovLaws (discreteTransitions p) := by
    apply mem_markovLaws_of_ordered_cylinders (discreteTransitions p) hp P
    intro t ts ht A hA
    rw [hmarginal t]
    exact ⟨(hfinite t ts ht A hA).1, hcylinder t ts ht A hA⟩
  -- Translating an ordered rectangle leaves its entrance integral unchanged.
  have hstationary (k : ℤ) :
      MeasurePreserving (integerShift k) (P : Measure (ℤ → E)) (P : Measure (ℤ → E)) := by
    have hshift := integerShift_measurable_provider (E := E) k
    have hmap : P.map (integerShift k) = P := by
      apply eq_of_ordered_cylinder_eq (E := fun _ : ℤ => E)
      intro ts ht A hA
      rw [ProbabilityMeasure.map_apply' P hshift.aemeasurable
        (measurableSet_integer_rectangle ts A hA)]
      cases ts with
      | nil =>
        simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, ofPred_true,
          preimage_univ]
      | cons t ts =>
        have hk : ((t + k) :: ts.map (fun s => s + k)).IsChain (· < ·) := by
          exact List.isChain_map_of_isChain (fun s => s + k)
            (fun _ _ h => add_lt_add_left h k) ht
        have hevent := integerShift_preimage_rectangle k (t :: ts) A
        rw [hevent, List.map_cons, hcylinder (t + k) (ts.map (fun s => s + k)) hk
          (fun s => A (s - k)) (fun s => hA (s - k)),
          cylinderKernel_integer_translate p k A hA t ts ht hk, add_sub_cancel_right,
          hcylinder t ts ht A hA]
    exact ⟨hshift,
      congrArg (fun Q : ProbabilityMeasure (ℤ → E) => (Q : Measure (ℤ → E))) hmap⟩
  have hP : IsStationaryMarkovLaw p ν.val P := ⟨⟨hmarkov, hstationary⟩, hmarginal⟩
  refine ⟨P, hP, ?_⟩
  intro Q hQ
  -- The given-law cylinder provider identifies every other law with this extension.
  apply eq_of_ordered_cylinder_eq (E := fun _ : ℤ => E)
  intro ts ht A hA
  cases ts with
  | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, ofPred_true, measure_univ]
  | cons t ts =>
    exact (stationaryMarkovLaw_cylinder_provider p ν Q hQ t ts ht A hA).2.trans
      (hcylinder t ts ht A hA).symm

end ExtremeDecomposition

end
