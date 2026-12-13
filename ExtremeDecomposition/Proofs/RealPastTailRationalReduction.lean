module

public import ExtremeDecomposition.Proofs.RealPastTailRationalReductionAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

open RealPastTailReduction

/-- Dynkin (9.4), (9.6): real and rational past-tail conditioning agree on
measurable events, by extension from finite rectangles. -/
theorem realTime_tail_condExp_indicator {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : P ∈ realTimeMarkovLaws p) (C : Set (ProcessPath (fun _ : ℝ => E)))
    (hC : MeasurableSet C) :
    (P : Measure _)[C.indicator (fun _ => (1 : ℝ)) | realTimeTailField E] =ᵐ[(P : Measure _)]
    (P : Measure _)[C.indicator (fun _ => (1 : ℝ)) |
      (rationalTimeTailField E).comap rationalSkeleton] := by
  classical
  have hreal : realTimeTailField E ≤ MeasurableSpace.pi :=
    iInf_le_of_le (0 : ℝ) (past_le _)
  have hrat : (rationalTimeTailField E).comap rationalSkeleton ≤ MeasurableSpace.pi :=
    (MeasurableSpace.comap_mono (iInf_le _ (0 : ℚ))).trans
      ((rational_past_le 0).trans (past_le _))
  -- The finite rectangles form the generating π-system of the full product field.
  induction C, hC using MeasurableSpace.induction_on_inter
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (fun _ => MeasurableSet.univ)) with
  | empty => simp only [indicator_empty', condExp_zero]; exact ae_eq_rfl
  | basic C hC =>
    obtain ⟨s, A, hA, rfl⟩ := hC
    have hmeas : ∀ t, MeasurableSet (A t) := by
      simpa only [mem_univ_pi, mem_ofPred_eq] using hA
    have hrect := rectangle_tail_condExp p P hP (s.sort (· ≤ ·))
      s.sortedLT_sort.isChain A hmeas
    simpa only [Finset.mem_sort, Set.pi, Finset.mem_coe] using hrect
  | compl C hC ih =>
    -- Complements follow from linearity and preservation of constants.
    have hind : Cᶜ.indicator (fun _ => (1 : ℝ)) =
        (fun _ => (1 : ℝ)) - C.indicator (fun _ => (1 : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ C <;> simp [hω]
    rw [hind]
    have hint := (integrable_const (1 : ℝ) (μ := (P : Measure _))).indicator hC
    filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hint (realTimeTailField E),
      condExp_sub (integrable_const (1 : ℝ)) hint
        ((rationalTimeTailField E).comap rationalSkeleton), ih] with ω hω1 hω2 hω3
    rw [hω1, hω2]
    simp only [Pi.sub_apply, condExp_const hreal, condExp_const hrat, hω3]
  | iUnion D hdisj hD ih =>
    -- Disjoint unions follow by summing indicators; their total mass is finite.
    have hfin : (∑' i, ∫⁻ ω, ‖(D i).indicator (fun _ => (1 : ℝ)) ω‖ₑ
        ∂(P : Measure _)) ≠ ∞ := by
      simp only [enorm_indicator_eq_indicator_enorm, enorm_one, hD,
        lintegral_indicator, lintegral_const, Measure.restrict_apply_univ, one_mul,
        ← measure_iUnion hdisj hD, measure_ne_top, ne_eq, not_false_eq_true]
    have hsum1 := condExp_tsum (m := realTimeTailField E)
      (fun i => stronglyMeasurable_const.aestronglyMeasurable.indicator (hD i)) hfin
    have hsum2 := condExp_tsum (m := (rationalTimeTailField E).comap rationalSkeleton)
      (fun i => stronglyMeasurable_const.aestronglyMeasurable.indicator (hD i)) hfin
    have hsum_eq : (fun ω => ∑' i, (P : Measure _)[(D i).indicator
        (fun _ => (1 : ℝ)) | realTimeTailField E] ω) =ᵐ[(P : Measure _)]
        (fun ω => ∑' i, (P : Measure _)[(D i).indicator (fun _ => (1 : ℝ)) |
          (rationalTimeTailField E).comap rationalSkeleton] ω) := by
      filter_upwards [ae_all_iff.mpr ih] with ω hω
      exact tsum_congr hω
    rw [indicator_iUnion_of_pairwise_disjoint _ hdisj]
    exact hsum1.trans (hsum_eq.trans hsum2.symm)

/-- Dynkin (9.4), (9.6): every real past-tail event has, under a fixed Markov law,
an almost surely equal representative in the literal rational past tail. -/
theorem realTime_pastTail_has_rational_representative {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : P ∈ realTimeMarkovLaws p) (A : Set (ProcessPath (fun _ : ℝ => E)))
    (hA : MeasurableSet[realTimeTailField E] A) :
    ∃ B : Set (ProcessPath (fun _ : ℚ => E)), MeasurableSet[rationalTimeTailField E] B ∧
      ∀ᵐ ω ∂(P : Measure _), ω ∈ A ↔ rationalSkeleton ω ∈ B := by
  classical
  have hreal : realTimeTailField E ≤ MeasurableSpace.pi :=
    iInf_le_of_le (0 : ℝ) (past_le _)
  have hAmeas : MeasurableSet A := hreal A hA
  have hint : Integrable (A.indicator (fun _ => (1 : ℝ))) (P : Measure _) :=
    (integrable_const 1).indicator hAmeas
  -- Conditioning the tail indicator on its own field fixes it.
  have hself : (P : Measure _)[A.indicator (fun _ => (1 : ℝ)) | realTimeTailField E] =
      A.indicator (fun _ => (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hreal (stronglyMeasurable_const.indicator hA) hint
  have hce := realTime_tail_condExp_indicator p P hP A hAmeas
  rw [hself] at hce
  -- A threshold of the rational conditional expectation is a literal pullback event.
  have hlevel : MeasurableSet[(rationalTimeTailField E).comap rationalSkeleton]
      {ω | (1 / 2 : ℝ) < (P : Measure _)[A.indicator (fun _ => (1 : ℝ)) |
        (rationalTimeTailField E).comap rationalSkeleton] ω} :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  obtain ⟨B, hB, hpre⟩ := hlevel
  refine ⟨B, hB, ?_⟩
  filter_upwards [hce] with ω hω
  have hmem : rationalSkeleton ω ∈ B ↔
      (1 / 2 : ℝ) < (P : Measure _)[A.indicator (fun _ => (1 : ℝ)) |
        (rationalTimeTailField E).comap rationalSkeleton] ω :=
    Set.ext_iff.mp hpre ω
  rw [hmem, ← hω]
  by_cases hωA : ω ∈ A <;> norm_num [hωA]

end ExtremeDecomposition

end
