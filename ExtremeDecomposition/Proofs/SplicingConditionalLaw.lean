module

public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsUniqueFutureLawKernel
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel
public import ExtremeDecomposition.Proofs.SplicingPastAction
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

variable {S : Type*} [LinearOrder S] {E : S → Type*}
  [∀ s, MeasurableSpace (E s)]

private theorem splicing_past_le (s : S) :
    pastLE E s ≤ (inferInstance : MeasurableSpace (ProcessPath E)) := by
  exact iSup_le fun t => (measurable_pi_apply t.val).comap_le

private theorem measurable_splicing_future (s : S) :
    Measurable (restrictFuture (E := E) s) :=
  Measurable.of_eval fun t => measurable_pi_apply t.val

private theorem measurable_splicing_map (s : S) (ω : ProcessPath E) :
    Measurable (spliceFuture s ω) := by
  apply Measurable.of_eval
  intro t
  by_cases h : s < t
  · simpa only [spliceFuture, dite_eq_left h] using measurable_pi_apply (⟨t, h⟩ : Ioi s)
  · simpa only [spliceFuture, dite_eq_right h] using
      (measurable_const : Measurable (fun _ : FuturePath E s => ω t))

private theorem splicing_past_mem (s : S) {B : Set (ProcessPath E)}
    (hB : MeasurableSet[pastLE E s] B) (ω : ProcessPath E) (y : FuturePath E s) :
    spliceFuture s ω y ∈ B ↔ ω ∈ B := by
  let r : ProcessPath E → ((t : Iic s) → E t.val) := fun z t => z t.val
  have hm : pastLE E s ≤ MeasurableSpace.comap r inferInstance := by
    exact iSup_le fun t =>
      ((measurable_pi_apply t).comp (comap_measurable r)).comap_le
  obtain ⟨D, _, hD⟩ := hm _ hB
  have hr : r (spliceFuture s ω y) = r ω := by
    funext t
    exact dite_eq_right (not_lt_of_ge t.property)
  rw [← hD]
  change r (spliceFuture s ω y) ∈ D ↔ r ω ∈ D
  rw [hr]

private theorem splicing_rectangle_apply (s : S)
    (Q : E s → ProbabilityMeasure (FuturePath E s))
    (pi : MarkovKernel (ProcessPath E))
    (hrow : ∀ ω, pi.val ω = (Q (ω s) : Measure _).map (spliceFuture s ω))
    (B : Set (ProcessPath E)) (hB : MeasurableSet[pastLE E s] B)
    (A : Set (FuturePath E s)) (hA : MeasurableSet A) (ω : ProcessPath E) :
    pi.val ω (B ∩ restrictFuture s ⁻¹' A) =
      B.indicator (fun z => (Q (z s) : Measure _) A) ω := by
  classical
  have hpre : (spliceFuture s ω) ⁻¹' (B ∩ restrictFuture s ⁻¹' A) =
      if ω ∈ B then A else ∅ := by
    ext y
    have hf : restrictFuture s (spliceFuture s ω y) = y := by
      funext t
      exact dite_eq_left t.property
    simp only [mem_preimage, mem_inter_iff, splicing_past_mem s hB ω y, hf]
    by_cases hω : ω ∈ B <;> simp [hω]
  rw [hrow, Measure.map_apply (measurable_splicing_map s ω)
    ((splicing_past_le s _ hB).inter (hA.preimage (measurable_splicing_future s))), hpre]
  by_cases hω : ω ∈ B <;> simp [hω]

private theorem splicing_rectangles_generate (s : S) :
    let G : Set (Set (ProcessPath E)) := {D | ∃ B, MeasurableSet[pastLE E s] B ∧
      ∃ A : Set (FuturePath E s), MeasurableSet A ∧ D = B ∩ restrictFuture s ⁻¹' A}
    (inferInstance : MeasurableSpace (ProcessPath E)) = MeasurableSpace.generateFrom G ∧
      IsPiSystem G ∧ univ ∈ G := by
  classical
  dsimp only
  let G : Set (Set (ProcessPath E)) := {D | ∃ B, MeasurableSet[pastLE E s] B ∧
    ∃ A : Set (FuturePath E s), MeasurableSet A ∧ D = B ∩ restrictFuture s ⁻¹' A}
  have hpast (t : S) (ht : t ≤ s) :
      Measurable[pastLE E s] (fun ω : ProcessPath E => ω t) :=
    (comap_measurable (processCoordinate t)).mono
      (le_iSup (fun u : Iic s => MeasurableSpace.comap
        (processCoordinate u.val) inferInstance) ⟨t, ht⟩) le_rfl
  refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro D ⟨t, A, hA, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    by_cases ht : t ≤ s
    · exact ⟨(fun ω : ProcessPath E => ω t) ⁻¹' A, hA.preimage (hpast t ht),
        univ, MeasurableSet.univ, by simp⟩
    · have hst : s < t := lt_of_not_ge ht
      refine ⟨univ, MeasurableSet.univ,
        (fun y : FuturePath E s => y ⟨t, hst⟩) ⁻¹' A,
        hA.preimage (measurable_pi_apply _), ?_⟩
      simp only [univ_inter]
      rfl
  · apply MeasurableSpace.generateFrom_le
    rintro D ⟨B, hB, A, hA, rfl⟩
    exact (splicing_past_le s _ hB).inter (hA.preimage (measurable_splicing_future s))
  · rintro D ⟨B, hB, A, hA, rfl⟩ D' ⟨B', hB', A', hA', rfl⟩ _
    refine ⟨B ∩ B', hB.inter hB', A ∩ A', hA.inter hA', ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_preimage]
    tauto
  · exact ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, by simp⟩

private theorem splicing_future_setIntegral (s : S)
    (P : ProbabilityMeasure (ProcessPath E))
    (Q : E s → ProbabilityMeasure (FuturePath E s)) (hQ : Measurable Q)
    (A : Set (FuturePath E s)) (hA : MeasurableSet A)
    (hcond : (P : Measure _)[(restrictFuture s ⁻¹' A).indicator (fun _ => (1 : ℝ)) |
      pastLE E s] =ᵐ[(P : Measure _)] fun ω => ((Q (ω s) : Measure _) A).toReal)
    (B : Set (ProcessPath E)) (hB : MeasurableSet[pastLE E s] B) :
    ∫⁻ ω in B, (Q (ω s) : Measure _) A ∂(P : Measure _) =
      (P : Measure _) ((restrictFuture s ⁻¹' A) ∩ B) := by
  let f : ProcessPath E → ℝ≥0∞ := fun ω => (Q (ω s) : Measure _) A
  have hfm : Measurable f := (Measure.measurable_coe hA).comp
    (measurable_subtype_coe.comp (hQ.comp (measurable_pi_apply s)))
  have hint : Integrable ((restrictFuture s ⁻¹' A).indicator (fun _ => (1 : ℝ)))
      (P : Measure _) :=
    (integrable_const (1 : ℝ)).indicator (hA.preimage (measurable_splicing_future s))
  have hfinite : (∫⁻ ω in B, f ω ∂(P : Measure _)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (by simp : (∫⁻ _ω in B, (1 : ℝ≥0∞) ∂(P : Measure _)) ≠ ∞)
    exact lintegral_mono fun _ => prob_le_one
  apply (ENNReal.toReal_eq_toReal_iff' hfinite (measure_ne_top _ _)).mp
  rw [← integral_toReal hfm.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),
    ← integral_congr_ae hcond.restrict,
    setIntegral_condExp (splicing_past_le s) hint hB,
    setIntegral_indicator (hA.preimage (measurable_splicing_future s)), integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
  rw [inter_comm]

/-- Dynkin (9.3)–(9.5): a law is Markov precisely when splicing its future
at each time computes conditional expectations given the past. -/
theorem markovLaws_iff_splicing_statistics {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (π : S → MarkovKernel (ProcessPath E)) (hπ : ∀ s, IsSplicingKernel p s (π s))
    (P : ProbabilityMeasure (ProcessPath E)) :
    P ∈ markovLaws p ↔ ∀ s : S,
      IsSufficientStatisticFor ({P} : Set (ProbabilityMeasure (ProcessPath E)))
        (pastLE E s) (π s) := by
  classical
  -- The characterized future laws identify every splicing row, in both directions.
  have hfuture (s : S) := (existsUnique_futureLawKernel_provider p hp s).exists
  constructor
  · intro hP s
    let : IsMarkovKernel (π s).val := (π s).property
    obtain ⟨K, hK⟩ := hfuture s
    let Q (x : E s) : ProbabilityMeasure (FuturePath E s) :=
      ⟨K.val x, K.property.isProbabilityMeasure x⟩
    have hQ : Measurable Q := K.val.measurable.subtype_mk
    have hrow (ω : ProcessPath E) :
        (π s).val ω = (Q (ω s) : Measure _).map (spliceFuture s ω) := by
      obtain ⟨R, hR, hπR⟩ := hπ s ω
      have heq : R = Q (ω s) :=
        (existsUnique_futureLaw_provider p hp s (ω s)).unique hR (hK (ω s))
      rw [heq] at hπR
      exact hπR
    obtain ⟨R, hR, hPR⟩ := hP s
    have hcond (A : Set (FuturePath E s)) (hA : MeasurableSet A) :
        (P : Measure _)[(restrictFuture s ⁻¹' A).indicator (fun _ => (1 : ℝ)) |
          pastLE E s] =ᵐ[(P : Measure _)] fun ω => ((Q (ω s) : Measure _) A).toReal := by
      have heq (x : E s) : R x = Q x :=
        (existsUnique_futureLaw_provider p hp s x).unique (hR x) (hK x)
      simpa only [heq] using (hPR A hA).2
    -- Formula (9.5) starts with a past indicator times a future indicator.
    have hrect (C : Set (ProcessPath E)) (hC : MeasurableSet[pastLE E s] C) :
        (P : Measure _).restrict C = ((P : Measure _).restrict C).bind (π s).val := by
      obtain ⟨hgenerate, hpi, huniv⟩ := splicing_rectangles_generate (E := E) s
      have hbasic : ∀ D, (∃ B, MeasurableSet[pastLE E s] B ∧
          ∃ A : Set (FuturePath E s), MeasurableSet A ∧ D = B ∩ restrictFuture s ⁻¹' A) →
          (P : Measure _).restrict C D =
            (((P : Measure _).restrict C).bind (π s).val) D := by
        rintro D ⟨B, hB, A, hA, rfl⟩
        rw [Measure.restrict_apply ((splicing_past_le s _ hB).inter
          (hA.preimage (measurable_splicing_future s))),
          Measure.bind_apply ((splicing_past_le s _ hB).inter
            (hA.preimage (measurable_splicing_future s))) (π s).val.measurable.aemeasurable]
        simp_rw [splicing_rectangle_apply s Q (π s) hrow B hB A hA]
        rw [lintegral_indicator (splicing_past_le s _ hB),
          Measure.restrict_restrict (splicing_past_le s _ hB),
          splicing_future_setIntegral s P Q hQ A hA (hcond A hA) (B ∩ C) (hB.inter hC)]
        congr 1
        ext ω
        simp only [mem_inter_iff, mem_preimage]
        tauto
      -- The rectangle monotone class gives the conditional integral for every event.
      exact ext_of_generate_finite _ hgenerate hpi hbasic (hbasic univ huniv)
    apply (sufficientStatisticFor_iff_commonConditionalKernel_provider _ _ _).2
    refine ⟨splicing_past_le s, ?_⟩
    intro R hR A hA
    have hRP : R = P := Set.mem_singleton_iff.mp hR
    subst R
    have hbounded : IsBoundedMeasurable inferInstance (A.indicator (fun _ => (1 : ℝ))) := by
      refine ⟨measurable_const.indicator hA, 1, ?_⟩
      intro ω
      by_cases hω : ω ∈ A <;> simp [hω]
    obtain ⟨g, hg, hgm⟩ := (splicing_action_on_past p s (π s) (hπ s) K.val
      (fun x => ⟨Q x, hK x, rfl⟩) (existsUnique_futureLaw_provider p hp s)).1 _ hbounded
    have hgval : g = fun ω => ((π s).val ω A).toReal := by
      funext ω
      rw [(hg ω).2, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    have hint := hbounded.integrable (P : Measure _)
    have hgint : Integrable g (P : Measure _) :=
      (show IsBoundedMeasurable inferInstance g from
        ⟨hgm.1.mono (splicing_past_le s) le_rfl, hgm.2⟩).integrable _
    refine ⟨hint, ?_⟩
    rw [← hgval]
    apply Filter.EventuallyEq.symm
    apply ae_eq_condExp_of_forall_setIntegral_eq (splicing_past_le s) hint
      (fun _ _ _ => hgint.integrableOn) _
      hgm.1.stronglyMeasurable.aestronglyMeasurable
    intro C hC _
    rw [hgval, integral_toReal ((π s).val.measurable_coe hA).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
    have heq := congrArg (fun μ : Measure (ProcessPath E) => μ A) (hrect C hC)
    rw [Measure.restrict_apply hA, Measure.bind_apply hA (π s).val.measurable.aemeasurable] at heq
    rw [← heq, setIntegral_indicator hA, integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
    rw [inter_comm]
  · intro hstat s
    obtain ⟨K, hK⟩ := hfuture s
    let Q (x : E s) : ProbabilityMeasure (FuturePath E s) :=
      ⟨K.val x, K.property.isProbabilityMeasure x⟩
    refine ⟨Q, hK, ?_⟩
    intro A hA
    -- Testing on strict-future events recovers precisely the future law in (9.4).
    have hcommon := (sufficientStatisticFor_iff_commonConditionalKernel_provider _ _ _).1 (hstat s)
    have hpre := hA.preimage (measurable_splicing_future (E := E) s)
    obtain ⟨hint, hcond⟩ := hcommon.2 P (Set.mem_singleton P) _ hpre
    refine ⟨hint, hcond.trans (ae_of_all _ fun ω => ?_)⟩
    obtain ⟨R, hR, hrow⟩ := hπ s ω
    have heq : R = Q (ω s) :=
      (existsUnique_futureLaw_provider p hp s (ω s)).unique hR (hK (ω s))
    change ((π s).val ω (restrictFuture s ⁻¹' A)).toReal =
      ((Q (ω s) : Measure _) A).toReal
    rw [hrow, Measure.map_apply (measurable_splicing_map s ω) hpre, heq]
    congr 2
    ext y
    change restrictFuture s (spliceFuture s ω y) ∈ A ↔ y ∈ A
    have hf : restrictFuture s (spliceFuture s ω y) = y := by
      funext t
      exact dite_eq_left t.property
    rw [hf]

end ExtremeDecomposition

end
