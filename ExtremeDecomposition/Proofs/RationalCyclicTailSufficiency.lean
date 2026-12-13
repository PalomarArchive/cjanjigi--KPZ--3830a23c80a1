module

public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeStationaryMarkovLaws
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeTailField
public import ExtremeDecomposition.Provider.Markov.MarkovProcess.MarkovOpenEndpointHsufficient
public import ExtremeDecomposition.Provider.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsConvexClass
public import ExtremeDecomposition.Provider.Shift.Shift.HsufficientInvariantsOfShiftStable
public import ExtremeDecomposition.Proofs.MarkovCylinderFormula
public import ExtremeDecomposition.Proofs.MarkovCylinderCheck
public import Mathlib.Data.Nat.Factorial.Basic

/-!
Dynkin's Corollary to Lemma 6.1 and Theorems 9.1 and 12.1, on rational paths.
The corollary gives rows stationary under the selected cyclic shift only.
The original auxiliary's all-rational row requirement fails for the circle
rotation flow: its unit-shift invariant past tail retains the random phase,
while conditioning on that phase destroys rational stationarity. We therefore
apply the corollary to all Markov laws, and restrict only the conditional
identities to rational stationary inputs, retaining the same cyclic rows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

private theorem rationalTimeShift_measurable {E : Type*} [MeasurableSpace E] (q : ℚ) :
    Measurable (rationalTimeShift (E := E) q) :=
  Measurable.of_eval fun s => measurable_pi_apply (s + q)

private theorem cylinderKernel_rational_translate {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (q : ℚ) (A : ℚ → Set E)
    (hA : ∀ s, MeasurableSet (A s)) (t : ℚ) (ts : List ℚ)
    (ht : (t :: ts).IsChain (· < ·))
    (htr : ((t + q) :: ts.map (fun s => s + q)).IsChain (· < ·)) :
    cylinderKernel (rationalTimeTransitions p) (fun s => A (s - q))
        (fun s => hA (s - q)) (t + q) (ts.map (fun s => s + q)) htr =
      cylinderKernel (rationalTimeTransitions p) A hA t ts ht := by
  induction ts generalizing t with
  | nil => rfl
  | cons u ts ih =>
    -- In (9.2), translation preserves each successive time gap and event.
    change cylinderKernel _ _ _ (u + q) (ts.map (fun s => s + q)) htr.tail ∘ₖ _ =
      cylinderKernel _ _ _ u ts ht.tail ∘ₖ _
    rw [ih u ht.tail htr.tail]
    have hgap : rationalTimeTransitions p (t + q) (u + q) htr.rel =
        rationalTimeTransitions p t u ht.rel := by
      unfold rationalTimeTransitions
      congr 2
      apply Subtype.ext
      simp only [Rat.cast_add, add_sub_add_right_eq_sub]
    simp only [hgap, add_sub_cancel_right]

private theorem markovLaws_rationalTimeShift_stable {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMarkovTransitionFunction (rationalTimeTransitions p)) (q : ℚ) :
    ∀ P ∈ markovLaws (rationalTimeTransitions p),
      P.map (rationalTimeShift q) ∈ markovLaws (rationalTimeTransitions p) := by
  intro P hP
  -- Check (9.2)–(9.4) after the order equivalence s ↦ s + q.
  apply mem_markovLaws_of_ordered_cylinders (rationalTimeTransitions p) hp
  intro t ts ht A hA
  have htr : ((t + q) :: ts.map (fun s => s + q)).IsChain (· < ·) :=
    List.isChain_cons_map_of_isChain_cons (fun s => s + q)
      (fun _ _ h => add_lt_add_left h q) ht
  have hformula := markovLaw_ordered_cylinder (rationalTimeTransitions p) P hP
    (t + q) (ts.map (fun s => s + q)) htr
    (fun s => A (s - q)) (fun s => hA (s - q))
  have hkernel := cylinderKernel_rational_translate p q A hA t ts ht htr
  refine ⟨(cylinderKernel (rationalTimeTransitions p) A hA t ts ht).measurable_coe
    MeasurableSet.univ, ?_⟩
  -- Pullback translates the cylinder times; subtraction is the inverse map.
  have hmeas : MeasurableSet {ω : ℚ → E | ∀ s ∈ t :: ts, ω s ∈ A s} :=
    MeasurableSet.pi (t :: ts).finite_toSet.countable (fun s _ => hA s)
  have hpre : rationalTimeShift q ⁻¹' {ω : ℚ → E | ∀ s ∈ t :: ts, ω s ∈ A s} =
      {ω | ∀ s ∈ (t + q) :: ts.map (fun s => s + q), ω s ∈ A (s - q)} := by
    ext ω
    change (∀ s ∈ t :: ts, ω (s + q) ∈ A s) ↔
      (∀ s ∈ (t + q) :: ts.map (fun s => s + q), ω s ∈ A (s - q))
    simp only [List.mem_cons, forall_eq_or_imp, List.forall_mem_map, add_sub_cancel_right]
  -- The first marginal is transported by the same coordinate translation.
  have hmarg :
      ((P.map (rationalTimeShift q)).map (processCoordinate t) : Measure E) =
        (P.map (processCoordinate (t + q)) : Measure E) := by
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map
      (show Measurable (processCoordinate (E := fun _ : ℚ => E) t) from
        measurable_pi_apply t) (rationalTimeShift_measurable q)]
    rfl
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (rationalTimeShift_measurable q) hmeas, hpre, hformula.2]
  rw [hkernel, add_sub_cancel_right, hmarg]

private theorem rationalTimeShift_past_measurable {E : Type*} [MeasurableSpace E]
    (q s : ℚ) :
    (@Measurable (ℚ → E) (ℚ → E) (pastLE (fun _ : ℚ => E) (s + q))
      (pastLE (fun _ : ℚ => E) s) (rationalTimeShift q)) ∧
    @Measurable (ℚ → E) (ℚ → E) (pastLT (fun _ : ℚ => E) (s + q))
      (pastLT (fun _ : ℚ => E) s) (rationalTimeShift q) := by
  constructor
  · -- Translate the inclusive cutoff and each generating past coordinate.
    rw [measurable_iff_comap_le]
    unfold pastLE coordinateField
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun t => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le
      (⟨t.val + q, add_le_add_left t.property q⟩ : Set.Iic (s + q)) le_rfl
  · -- Translation also preserves the strict cutoff used in Theorem 9.1.
    rw [measurable_iff_comap_le]
    unfold pastLT coordinateField
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun t => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le
      (⟨t.val + q, add_lt_add_left t.property q⟩ : Set.Iio (s + q)) le_rfl

private theorem rationalTimeTailField_eq_markovTailField {E : Type*} [MeasurableSpace E] :
    rationalTimeTailField E = markovTailField (fun _ : ℚ => E) := by
  -- An earlier rational cutoff puts every inclusive past inside the strict past.
  apply le_antisymm
  · refine le_iInf fun s => ?_
    obtain ⟨r, hrs⟩ := exists_lt s
    refine (iInf_le (fun t => pastLE (fun _ : ℚ => E) t) r).trans ?_
    refine iSup_le fun t => ?_
    exact le_iSup_of_le (⟨t.val, t.property.trans_lt hrs⟩ : Set.Iio s) le_rfl
  · refine le_iInf fun s => (iInf_le (fun t => pastLT (fun _ : ℚ => E) t) s).trans ?_
    refine iSup_le fun t => ?_
    have ht : t.val < s := t.property
    exact le_iSup_of_le (⟨t.val, ht.le⟩ : Set.Iic s) le_rfl

private theorem rationalTimeShift_tail_measurable {E : Type*} [MeasurableSpace E]
    (q : ℚ) :
    @Measurable (ℚ → E) (ℚ → E) (rationalTimeTailField E)
      (rationalTimeTailField E) (rationalTimeShift q) := by
  -- At each source cutoff s, use the target cutoff s - q.
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro s
  have h := (rationalTimeShift_past_measurable (E := E) q (s - q)).1
    (MeasurableSpace.measurableSet_iInf.mp hA (s - q))
  have hs : s - q + q = s := sub_add_cancel s q
  rw [hs] at h
  exact h

/-- Dynkin's Corollary to Lemma 6.1, Theorems 9.1 and 12.1, with DY-E27:
the cyclic invariant past tail is H-sufficient for Markov laws stationary
under the selected factorial-step shift. -/
theorem rationalTime_cyclicInvariantTail_isHSufficient_for_cyclicMarkovLaws
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMarkovTransitionFunction (rationalTimeTransitions p)) (n : ℕ) :
    let q := ((Nat.factorial n : ℚ)⁻¹)
    IsHSufficient
      {P : ProbabilityMeasure (ProcessPath (fun _ : ℚ => E)) |
        P ∈ markovLaws (rationalTimeTransitions p) ∧
        MeasurePreserving (rationalTimeShift q) (P : Measure (ℚ → E))
          (P : Measure (ℚ → E))}
      (@MeasurableSpace.invariants _ (rationalTimeTailField E) (rationalTimeShift q)) := by
  dsimp only
  let q : ℚ := (Nat.factorial n : ℚ)⁻¹
  have hθ : Measurable (rationalTimeShift (E := E) q) := rationalTimeShift_measurable q
  -- Theorem 9.1 gives H-sufficiency of the ordinary Markov past tail.
  have htail : IsHSufficient (markovLaws (rationalTimeTransitions p))
      (rationalTimeTailField E) := by
    rw [rationalTimeTailField_eq_markovTailField]
    exact (markov_openEndpoint_hsufficient_provider (rationalTimeTransitions p) hp).1
  -- The specification identifies the Markov class; DY-E27 uses its barycentric closure.
  obtain ⟨spec, _, hlaws⟩ := exists_markovSpecification_provider (rationalTimeTransitions p) hp
  have hconvex : IsConvexClass (markovLaws (rationalTimeTransitions p)) := by
    rw [hlaws]
    exact spec.gibbsStates_isConvexClass_provider
  have hpath : IsBSpace (ProcessPath (fun _ : ℚ => E)) :=
    processPath_isBSpace_provider (fun _ : ℚ => E)
  -- The corollary applies to all Markov laws, retaining only cyclic stationarity in rows.
  have hcyclic := hsufficient_invariants_of_shift_stable_provider hpath
    (rationalTimeShift q) hθ (markovLaws (rationalTimeTransitions p))
    (rationalTimeTailField E) htail.choose_spec.1.1 hconvex
    (markovLaws_rationalTimeShift_stable p hp q)
    (rationalTimeShift_tail_measurable q) htail
  have hclass : markovLaws (rationalTimeTransitions p) ∩
      invariantMeasures (shiftKernel (rationalTimeShift q) hθ) =
      {P : ProbabilityMeasure (ProcessPath (fun _ : ℚ => E)) |
        P ∈ markovLaws (rationalTimeTransitions p) ∧
        MeasurePreserving (rationalTimeShift q) (P : Measure (ℚ → E))
          (P : Measure (ℚ → E))} := by
    ext P
    exact and_congr Iff.rfl
      (isInvariantMeasure_shiftKernel_iff_measurePreserving_provider (rationalTimeShift q) hθ P)
  rw [hclass] at hcyclic
  exact hcyclic

/-- Dynkin's Corollary to Lemma 6.1 and Theorem 12.1: the same cyclic-tail
kernel conditions both cyclic and fully rational stationary Markov inputs;
its rows are required to be stationary only under the selected cyclic shift. -/
theorem exists_rationalTime_cyclicInvariantTail_commonConditionalKernel
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMarkovTransitionFunction (rationalTimeTransitions p)) (n : ℕ) :
    let q := ((Nat.factorial n : ℚ)⁻¹)
    let C := {P : ProbabilityMeasure (ProcessPath (fun _ : ℚ => E)) |
      P ∈ markovLaws (rationalTimeTransitions p) ∧
      MeasurePreserving (rationalTimeShift q) (P : Measure (ℚ → E))
        (P : Measure (ℚ → E))}
    ∃ Q : MarkovKernel (ProcessPath (fun _ : ℚ => E)),
      IsCommonConditionalKernel C
        (@MeasurableSpace.invariants _ (rationalTimeTailField E) (rationalTimeShift q)) Q ∧
      HasRowsInClass C Q ∧
      IsCommonConditionalKernel (rationalTimeStationaryMarkovLaws p)
        (@MeasurableSpace.invariants _ (rationalTimeTailField E) (rationalTimeShift q)) Q := by
  dsimp only
  -- Keep the witness from the cyclic-class corollary unchanged.
  obtain ⟨Q, hcond, hrows⟩ :=
    rationalTime_cyclicInvariantTail_isHSufficient_for_cyclicMarkovLaws p hp n
  refine ⟨Q, hcond, hrows, hcond.1, ?_⟩
  -- Full rational stationarity includes the selected factorial-step stationarity.
  intro P hP A hA
  exact hcond.2 P ⟨hP.1, hP.2 _⟩ A hA

end ExtremeDecomposition

end
