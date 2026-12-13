module

public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeInvariantTailField
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeInvariantTailField
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalSkeletonMeasurable
public import ExtremeDecomposition.Proofs.MarkovMarginalBind
public import ExtremeDecomposition.Proofs.OrderedCylinders
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition.RationalTailPullback

/-- Dynkin (9.4): the past coordinate field lies in the product field. -/
theorem past_le {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (s : S) :
    pastLE E s ≤ (inferInstance : MeasurableSpace (ProcessPath E)) := by
  apply iSup_le
  intro t
  exact (measurable_pi_apply t.val).comap_le

/-- Dynkin §9.2: pulling back a rational past-tail event gives a real past-tail event. -/
theorem pullback_tail {E : Type*} [MeasurableSpace E]
    {B : Set (ProcessPath (fun _ : ℚ => E))}
    (hB : MeasurableSet[rationalTimeTailField E] B) :
    MeasurableSet[realTimeTailField E] (rationalSkeleton ⁻¹' B) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro s
  obtain ⟨q, hq⟩ := exists_rat_lt s
  have hle : (pastLE (fun _ : ℚ => E) q).comap rationalSkeleton ≤
      pastLE (fun _ : ℝ => E) s := by
    change (⨆ t : Set.Iic q, MeasurableSpace.comap
      (processCoordinate (E := fun _ : ℚ => E) t.val) inferInstance).comap
      rationalSkeleton ≤ _
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le
      (⟨(t.val : ℝ), (Rat.cast_le.mpr t.property).trans hq.le⟩ : Set.Iic s) le_rfl
  exact hle _ ⟨B, MeasurableSpace.measurableSet_iInf.mp hB q, rfl⟩

/-- Dynkin (9.4): conditioning on an event in every past preserves the Markov law.
The normalization is a finite positive scalar. -/
theorem normalized_markov {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E)
    (P R : ProbabilityMeasure (ProcessPath E)) (hP : P ∈ markovLaws p)
    (A : Set (ProcessPath E)) (hA : ∀ s, MeasurableSet[pastLE E s] A)
    (hpos : (P : Measure _) A ≠ 0)
    (hR : (R : Measure _) = ((P : Measure _) A)⁻¹ • (P : Measure _).restrict A) :
    R ∈ markovLaws p := by
  let μ : Measure (ProcessPath E) := P
  let c := (μ A)⁻¹
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr hpos
  have habs : (R : Measure _) ≪ μ := by
    rw [hR]
    exact Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  intro s
  obtain ⟨Q, hQ, hcond⟩ := hP s
  refine ⟨Q, hQ, ?_⟩
  intro B hB
  obtain ⟨hint, hce⟩ := hcond B hB
  let f := (restrictFuture s ⁻¹' B).indicator (fun _ => (1 : ℝ))
  have hle := past_le (E := E) s
  have hintR : Integrable f (R : Measure _) := by
    rw [hR]
    exact hint.restrict.smul_measure hc
  refine ⟨hintR, ?_⟩
  -- Absorb A into each past test, then multiply both integrals by c.
  have hsame : μ[f | pastLE E s] =ᵐ[(R : Measure _)]
      (R : Measure _)[f | pastLE E s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hle hintR
    · intro C hC _
      rw [hR]
      exact integrable_condExp.restrict.smul_measure hc |>.restrict
    · intro C hC _
      rw [hR, Measure.restrict_smul,
        integral_smul_measure, integral_smul_measure,
        Measure.restrict_restrict (hle _ hC)]
      rw [setIntegral_condExp hle hint (hC.inter (hA s))]
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  exact hsame.symm.trans (habs.ae_eq hce)

variable {E : Type*} [MeasurableSpace E]

/-- Dynkin §12.1: restriction to an invariant event preserves shift stationarity. -/
theorem normalized_shift (P R : ProbabilityMeasure (ℝ → E)) (u : ℝ)
    (hP : MeasurePreserving (realTimeShift (E := E) u) (P : Measure _) (P : Measure _))
    (A : Set (ℝ → E)) (hA : MeasurableSet A) (hinv : realTimeShift u ⁻¹' A = A)
    (hR : (R : Measure _) = ((P : Measure _) A)⁻¹ • (P : Measure _).restrict A) :
    MeasurePreserving (realTimeShift (E := E) u) (R : Measure _) (R : Measure _) := by
  refine ⟨hP.measurable, ?_⟩
  rw [hR, Measure.map_smul, ← hinv, ← Measure.restrict_map hP.measurable hA,
    hP.map_eq, hinv]
  exact hP.measurable.aemeasurable

/-- Dynkin §12.2: a stationary shift identifies the corresponding one-time marginals. -/
theorem marginal_shift (R : ProbabilityMeasure (ℝ → E)) (u : ℝ)
    (hR : MeasurePreserving (realTimeShift (E := E) u) (R : Measure _) (R : Measure _)) (t : ℝ) :
    R.map (processCoordinate (t + u)) = R.map (processCoordinate t) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  calc
    (R : Measure (ℝ → E)).map (processCoordinate (t + u)) =
        ((R : Measure (ℝ → E)).map (realTimeShift u)).map (processCoordinate t) :=
      (Measure.map_map (measurable_pi_apply t) hR.measurable (μ := (R : Measure (ℝ → E)))).symm
    _ = (R : Measure (ℝ → E)).map (processCoordinate t) := by rw [hR.map_eq]

/-- Dynkin §12.1: translating all observation times preserves the transition gaps. -/
theorem cylinderKernel_translate (p : ℝ≥0 → MarkovKernel E)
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

/-- Dynkin §12.1: constant entrance marginals make the ordered cylinder laws stationary. -/
theorem stationary_of_entrance_cylinders (p : ℝ≥0 → MarkovKernel E)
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

end ExtremeDecomposition.RationalTailPullback

end
