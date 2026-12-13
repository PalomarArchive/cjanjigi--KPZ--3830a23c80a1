module

public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsRealTimeStationaryMarkovLaw
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributions
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeTransitionsIsMarkovTransitionFunction
public import ExtremeDecomposition.Proofs.EntranceFiniteDimensions
public import ExtremeDecomposition.Proofs.OrderedCylinders
public import ExtremeDecomposition.Proofs.MarkovCylinderFormula
public import ExtremeDecomposition.Proofs.MarkovCylinderCheckArbitrary
public import PathLaws.Extension.Provider.KolmogorovExtension

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

variable {E : Type*} [MeasurableSpace E]

private theorem stationary_entrance_coherent (p : ℝ≥0 → MarkovKernel E)
    (ν : realTimeStationaryDistributions p) :
    ∀ s t (hst : s < t),
      (ν.val : Measure E).bind (realTimeTransitions p s t hst) = (ν.val : Measure E) := by
  intro s t hst
  -- State stationarity is exactly the entrance-law bind identity.
  apply Measure.ext
  intro A hA
  change ((ν.val : Measure E).bind (p ⟨t - s, (sub_pos.mpr hst).le⟩).val) A = _
  rw [Measure.bind_apply hA (p ⟨t - s, (sub_pos.mpr hst).le⟩).val.measurable.aemeasurable]
  exact ((ν.property ⟨t - s, (sub_pos.mpr hst).le⟩) A hA).2.symm

private theorem entrance_extension_rectangle (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMarkovTransitionFunction (realTimeTransitions p))
    (ν : ProbabilityMeasure E) (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : IsProjectiveLimit (P : Measure (ProcessPath (fun _ : ℝ => E)))
      (entranceFiniteMeasure (realTimeTransitions p) (fun _ => ν)))
    (t : ℝ) (ts : List ℝ) (ht : (t :: ts).IsChain (· < ·))
    (A : ℝ → Set E) (hA : ∀ s, MeasurableSet (A s)) :
    (P : Measure (ProcessPath (fun _ : ℝ => E))) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
      ∫⁻ x, cylinderKernel (realTimeTransitions p) A hA t ts ht x univ
        ∂((ν : Measure E).restrict (A t)) := by
  classical
  have hrect : MeasurableSet
      {x : (s : (t :: ts).toFinset) → E | ∀ s, x s ∈ A s.val} :=
    MeasurableSet.univ_pi' (fun s => hA s.val)
  have hevent : {ω : ProcessPath (fun _ : ℝ => E) | ∀ s ∈ t :: ts, ω s ∈ A s} =
      cylinder (t :: ts).toFinset
        {x : (s : (t :: ts).toFinset) → E | ∀ s, x s ∈ A s.val} := by
    ext ω
    simp only [cylinder, mem_preimage, mem_ofPred_eq, List.mem_toFinset,
      Subtype.forall, Finset.restrict]
  -- The extension evaluates a cylinder by its prescribed finite marginal.
  rw [hevent, hP.measure_cylinder _ hrect]
  exact entranceFiniteMeasure_ordered_rectangle (realTimeTransitions p) hp
    (fun _ => ν) t ts ht A hA

private theorem marginal_eq_of_entrance_cylinders (p : ℝ≥0 → MarkovKernel E)
    (ν : ProbabilityMeasure E) (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : ∀ (t : ℝ) (ts : List ℝ) (ht : (t :: ts).IsChain (· < ·))
      (A : ℝ → Set E) (hA : ∀ s, MeasurableSet (A s)),
      (P : Measure (ProcessPath (fun _ : ℝ => E))) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
        ∫⁻ x, cylinderKernel (realTimeTransitions p) A hA t ts ht x univ
          ∂((ν : Measure E).restrict (A t))) (t : ℝ) :
    P.map (processCoordinate t) = ν := by
  apply Subtype.ext
  change (P.map (processCoordinate t) : Measure E) = (ν : Measure E)
  apply Measure.ext
  intro A hA
  have hsingle := hP t [] (List.isChain_singleton t) (fun _ => A) (fun _ => hA)
  have hcoord : Measurable (processCoordinate (E := fun _ : ℝ => E) t) := measurable_pi_apply t
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hcoord hA]
  change (P : Measure (ProcessPath (fun _ : ℝ => E))) {ω | ω t ∈ A} = (ν : Measure E) A
  simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq,
    cylinderKernel, Kernel.discard_apply, measure_univ, lintegral_one,
    Measure.restrict_apply_univ] using hsingle

private theorem cylinderKernel_translate (p : ℝ≥0 → MarkovKernel E)
    (u : ℝ) (A : ℝ → Set E) (hA : ∀ s, MeasurableSet (A s))
    (t : ℝ) (ts : List ℝ) (ht : (t :: ts).IsChain (· < ·))
    (hu : ((t + u) :: ts.map (fun s => s + u)).IsChain (· < ·)) :
    cylinderKernel (realTimeTransitions p) (fun s => A (s - u))
      (fun s => hA (s - u)) (t + u) (ts.map (fun s => s + u)) hu =
      cylinderKernel (realTimeTransitions p) A hA t ts ht := by
  induction ts generalizing t with
  | nil => rfl
  | cons s ts ih =>
    change cylinderKernel _ _ _ (s + u) (ts.map (fun r => r + u)) hu.tail ∘ₖ _ =
      cylinderKernel _ _ _ s ts ht.tail ∘ₖ _
    rw [ih s ht.tail hu.tail]
    have hgap : realTimeTransitions p (t + u) (s + u) hu.rel =
        realTimeTransitions p t s ht.rel := by
      unfold realTimeTransitions
      congr 2
      apply Subtype.ext
      exact add_sub_add_right_eq_sub s t u
    simp only [hgap, add_sub_cancel_right]

private theorem stationary_of_entrance_cylinders (p : ℝ≥0 → MarkovKernel E)
    (ν : ProbabilityMeasure E) (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : ∀ (t : ℝ) (ts : List ℝ) (ht : (t :: ts).IsChain (· < ·))
      (A : ℝ → Set E) (hA : ∀ s, MeasurableSet (A s)),
      (P : Measure (ProcessPath (fun _ : ℝ => E))) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
        ∫⁻ x, cylinderKernel (realTimeTransitions p) A hA t ts ht x univ
          ∂((ν : Measure E).restrict (A t))) (u : ℝ) :
    MeasurePreserving (realTimeShift u) (P : Measure (ℝ → E)) (P : Measure (ℝ → E)) := by
  have hshift : Measurable (realTimeShift (E := E) u) :=
    Measurable.of_eval fun t => measurable_pi_apply (t + u)
  -- Translating an ordered cylinder preserves its initial marginal and all time gaps.
  have heq : P.map (realTimeShift u) = P := by
    apply eq_of_ordered_cylinder_eq
    intro ts ht A hA
    have hrect : MeasurableSet {ω : ProcessPath (fun _ : ℝ => E) | ∀ t ∈ ts, ω t ∈ A t} := by
      have hevent : {ω : ProcessPath (fun _ : ℝ => E) | ∀ t ∈ ts, ω t ∈ A t} =
          ⋂ t ∈ ts, (fun ω => ω t) ⁻¹' A t := by
        ext ω
        simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
      rw [hevent]
      exact ts.finite_toSet.measurableSet_biInter
        (fun t _ => (hA t).preimage (measurable_pi_apply t))
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hshift hrect]
    cases ts with
    | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, ofPred_true,
        preimage_univ]
    | cons t ts =>
      have hu : ((t + u) :: ts.map (fun s => s + u)).IsChain (· < ·) := by
        exact (List.isChain_map (fun s => s + u)).2
          (ht.imp (fun _ _ h => add_lt_add_left h u))
      have hevent : realTimeShift u ⁻¹'
          {ω : ProcessPath (fun _ : ℝ => E) | ∀ s ∈ t :: ts, ω s ∈ A s} =
          {ω | ∀ s ∈ (t + u) :: ts.map (fun s => s + u), ω s ∈ A (s - u)} := by
        ext ω
        simp only [mem_preimage, mem_ofPred_eq, realTimeShift, List.mem_cons,
          forall_eq_or_imp, List.forall_mem_map]
        change (ω (t + u) ∈ A t ∧ ∀ a ∈ ts, ω (a + u) ∈ A a) ↔
          ω (t + u) ∈ A (t + u - u) ∧ ∀ a ∈ ts, ω (a + u) ∈ A (a + u - u)
        rw [add_sub_cancel_right t u]
        have htail : (∀ a ∈ ts, ω (a + u) ∈ A a) ↔
            ∀ a ∈ ts, ω (a + u) ∈ A (a + u - u) := by
          apply forall_congr'
          intro a
          rw [add_sub_cancel_right a u]
        exact and_congr Iff.rfl htail
      rw [hevent, hP (t + u) _ hu _ (fun s => hA (s - u)), hP t ts ht A hA,
        cylinderKernel_translate p u A hA t ts ht hu, add_sub_cancel_right]
  exact ⟨hshift, congrArg (fun Q : ProbabilityMeasure (ℝ → E) => (Q : Measure (ℝ → E))) heq⟩

/-- Dynkin §12.2 and (10.1), with exit law one: every stationary state
distribution determines exactly one stationary real-time Markov path law. -/
theorem existsUnique_realTimeStationaryMarkovLaw_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (ν : realTimeStationaryDistributions p) :
    ∃! P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)),
      IsRealTimeStationaryMarkovLaw p ν.val P := by
  have htrans := realTimeTransitions_isMarkovTransitionFunction_provider p hp
  -- Dynkin §12.2: use the constant entrance law in (10.1), with exit law one.
  have hentrance := stationary_entrance_coherent p ν
  have hprob : ∀ J, IsProbabilityMeasure
      (entranceFiniteMeasure (realTimeTransitions p) (fun _ : ℝ => ν.val) J) :=
    entranceFiniteMeasure_isProbability (realTimeTransitions p) htrans (fun _ => ν.val)
  have hprojective := entranceFiniteMeasure_projective (realTimeTransitions p)
    htrans (fun _ => ν.val) hentrance
  -- Extend these consistent finite-dimensional probabilities by Kolmogorov extension.
  obtain ⟨μ, hμ, _⟩ := PathLaws.existsUnique_projective_limit_probability_measure_provider
    ℝ (fun _ => E) (entranceFiniteMeasure (realTimeTransitions p) (fun _ => ν.val)) hprojective
  let P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)) := ⟨μ, hμ.1⟩
  have hcyl := entrance_extension_rectangle p htrans ν.val P hμ.2
  have hmarg := marginal_eq_of_entrance_cylinders p ν.val P hcyl
  -- Check (9.4) using the accepted converse for ordered cylinders.
  have hmarkov : P ∈ realTimeMarkovLaws p := by
    apply mem_markovLaws_of_ordered_cylinders_arbitrary (realTimeTransitions p) htrans P
    intro t ts ht A hA
    rw [hmarg t]
    exact hcyl t ts ht A hA
  -- The same cylinder formula is unchanged under each real translation.
  have hstationary := stationary_of_entrance_cylinders p ν.val P hcyl
  refine ⟨P, ⟨⟨hmarkov, hstationary⟩, hmarg⟩, ?_⟩
  intro Q hQ
  -- Formula (9.4) determines every ordered cylinder from the shared marginals.
  apply eq_of_ordered_cylinder_eq
  intro ts ht A hA
  cases ts with
  | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      ofPred_true, measure_univ]
  | cons t ts =>
    have hQcyl := (markovLaw_ordered_cylinder (realTimeTransitions p) Q hQ.1.1
      t ts ht A hA).2
    rw [hQ.2 t] at hQcyl
    exact hQcyl.trans (hcyl t ts ht A hA).symm

end ExtremeDecomposition

end
