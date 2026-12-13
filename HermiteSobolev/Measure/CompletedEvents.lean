module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.Independence.Basic

/-!
# Completed events

General completion and null augmentation tools for `sec:WNsetting` and
`prop:mixing`. Algebra approximation controls completed events in
symmetric-difference mass; adjoining ambient null events preserves independence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal symmDiff

namespace HermiteSobolev

/-- Completing the source leaves a measurable pushforward unchanged
(`sec:WNsetting`, `prop:mixing`). -/
theorem map_completion_of_measurable
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) {F : Ω → E} (hF : @Measurable Ω E mΩ mE F) :
    @Measure.map Ω E (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))
      mE F P.completion =
      @Measure.map Ω E mΩ mE F P := by
  -- The original measurable map is also measurable on the completed source.
  have hFc : @Measurable Ω E
      (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) mE F :=
    hF.nullMeasurable.measurable'
  -- Completion agrees with the original measure on every preimage.
  apply Measure.ext
  intro s hs
  exact (Measure.map_apply hFc hs).trans
    ((Measure.completion_apply P (F ⁻¹' s)).trans (Measure.map_apply hF hs).symm)

/-- Restricting the completion to the original measurable space recovers the
same measure (`sec:WNsetting`, `prop:mixing`). -/
theorem completion_trim
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) :
    @Measure.trim Ω mΩ _ P.completion (show mΩ ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) from
        fun _ hs => hs.nullMeasurableSet) = P := by
  -- Trimming and completion both preserve the mass of original measurable sets.
  apply Measure.ext
  intro s hs
  exact (trim_measurableSet_eq _ hs).trans (Measure.completion_apply P s)

/-- A fixed measure-preserving map preserves the completion (`sec:WNsetting`). -/
theorem _root_.MeasureTheory.MeasurePreserving.completion_self
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → Ω}
    (hT : MeasureTheory.MeasurePreserving T P P) :
    @MeasureTheory.MeasurePreserving (NullMeasurableSpace Ω P) (NullMeasurableSpace Ω P)
      _ _ T P.completion P.completion := by
  have hmeas : @Measurable (NullMeasurableSpace Ω P) (NullMeasurableSpace Ω P) _ _ T := by
    intro s hs
    change @NullMeasurableSet Ω mΩ s P at hs
    change @NullMeasurableSet Ω mΩ (T ⁻¹' s) P
    exact hs.preimage hT.quasiMeasurePreserving
  refine ⟨hmeas, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hmeas hs]
  change P (T ⁻¹' s) = P s
  exact hT.measure_preimage hs

/-- Every completed event is approximable by a generating algebra (`prop:mixing`). -/
theorem completed_event_approximation
    {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (𝒜 : Set (Set Ω)) (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : m = MeasurableSpace.generateFrom 𝒜)
    (A : Set Ω) (hA : NullMeasurableSet A P)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B ∈ 𝒜, P (A ∆ B) < ENNReal.ofReal ε := by
  have hd := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
    (μ := P) h𝒜 hgen).completion
  exact hd.approx A hA (show P A ≠ ∞ from measure_ne_top _ _) ε hε

/-- Null augmentation does not change events modulo null sets (`sec:WNsetting`). -/
theorem null_augmented_event_representative
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (A : Set Ω)
    (hA : @MeasurableSet Ω
      (m ⊔ MeasurableSpace.generateFrom
        {N : Set Ω | @MeasurableSet Ω mΩ N ∧ P N = 0}) A) :
    ∃ B : Set Ω, @MeasurableSet Ω m B ∧ A =ᵐ[P] B := by
  -- Generate the augmented sigma-algebra from base events and ambient null events.
  have heq : m ⊔ MeasurableSpace.generateFrom
      {N : Set Ω | @MeasurableSet Ω mΩ N ∧ P N = 0} =
      MeasurableSpace.generateFrom
        ({B : Set Ω | MeasurableSet[m] B} ∪
          {N : Set Ω | @MeasurableSet Ω mΩ N ∧ P N = 0}) := by
    rw [← MeasurableSpace.generateFrom_sup_generateFrom,
      @MeasurableSpace.generateFrom_measurableSet Ω m]
  rw [heq] at hA
  suffices ∃ B : Set Ω, MeasurableSet[m] B ∧ MeasurableSet[mΩ] B ∧ A =ᵐ[P] B by
    obtain ⟨B, hB, _, he⟩ := this
    exact ⟨B, hB, he⟩
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC s hs _ =>
    rcases hs with hs | hs
    · exact ⟨s, hs, hm s hs, EventuallyEq.rfl⟩
    · exact ⟨∅, @MeasurableSet.empty Ω m, @MeasurableSet.empty Ω mΩ, ae_eq_empty.mpr hs.2⟩
  | empty => exact ⟨∅, @MeasurableSet.empty Ω m, @MeasurableSet.empty Ω mΩ, EventuallyEq.rfl⟩
  | compl s _ ih =>
    obtain ⟨b, hb, hbΩ, he⟩ := ih
    exact ⟨bᶜ, hb.compl, hbΩ.compl, ae_eq_set_compl_compl.mpr he⟩
  | iUnion s _ ih =>
    choose b hb hbΩ he using ih
    refine ⟨⋃ n, b n, MeasurableSet.iUnion hb, MeasurableSet.iUnion hbΩ, ?_⟩
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp only [Set.mem_iUnion]
    exact propext (exists_congr fun n => Iff.of_eq (hx n))

/-- Independent sigma-algebras remain independent after null augmentation
(`sec:WNsetting`). -/
theorem iIndep_sup_null
    {I Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : I → MeasurableSpace Ω) (hm : ∀ i, m i ≤ ‹MeasurableSpace Ω›)
    (hind : iIndep m P) :
    iIndep (fun i => m i ⊔ MeasurableSpace.generateFrom
      {N : Set Ω | MeasurableSet N ∧ P N = 0}) P := by
  classical
  -- Replace each of the finitely many augmented events by its base representative.
  rw [iIndep_iff]
  intro S s hs
  have hreps := fun i (hi : i ∈ S) =>
    null_augmented_event_representative P (m i) (hm i) (s i) (hs i hi)
  choose b hb he using hreps
  let t : I → Set Ω := fun i => if hi : i ∈ S then b i hi else ∅
  have ht : ∀ i ∈ S, MeasurableSet[m i] (t i) := by
    intro i hi
    simpa only [t, dite_eq_left hi] using hb i hi
  have het : ∀ i ∈ S, s i =ᵐ[P] t i := by
    intro i hi
    simpa only [t, dite_eq_left hi] using he i hi
  calc
    P (⋂ i ∈ S, s i) = P (⋂ i ∈ S, t i) :=
      measure_congr (ae_eq_set_biInter S.countable_toSet het)
    _ = ∏ i ∈ S, P (t i) := hind.meas_biInter ht
    _ = ∏ i ∈ S, P (s i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact (measure_congr (het i hi)).symm

private theorem intersection_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A B C D : Set Ω)
    (hA : NullMeasurableSet A P) (hB : NullMeasurableSet B P)
    (hC : NullMeasurableSet C P) (hD : NullMeasurableSet D P) :
    |P.real (A ∩ B) - P.real (C ∩ D)| ≤ P.real (A ∆ C) + P.real (B ∆ D) := by
  -- Changing either factor changes the intersection only on its symmetric difference.
  have hsub : (A ∩ B) ∆ (C ∩ D) ⊆ (A ∆ C) ∪ (B ∆ D) := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢
    tauto
  exact (abs_measureReal_sub_le_measureReal_symmDiff (hA.inter hB) (hC.inter hD)).trans
    ((measureReal_mono hsub).trans (measureReal_union_le _ _))

private theorem product_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B C D : Set Ω)
    (hA : NullMeasurableSet A P) (hB : NullMeasurableSet B P)
    (hC : NullMeasurableSet C P) (hD : NullMeasurableSet D P) :
    |P.real A * P.real B - P.real C * P.real D| ≤
      P.real (A ∆ C) + P.real (B ∆ D) := by
  -- Both marginal probabilities are at most one.
  calc
    |P.real A * P.real B - P.real C * P.real D| =
        |(P.real A - P.real C) * P.real B + P.real C * (P.real B - P.real D)| := by
      congr 1
      ring
    _ ≤ |P.real A - P.real C| * P.real B + P.real C * |P.real B - P.real D| := by
      simpa only [abs_mul, abs_of_nonneg measureReal_nonneg] using abs_add_le
        ((P.real A - P.real C) * P.real B) (P.real C * (P.real B - P.real D))
    _ ≤ |P.real A - P.real C| + |P.real B - P.real D| := by
      exact add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one)
        (mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one)
    _ ≤ P.real (A ∆ C) + P.real (B ∆ D) :=
      add_le_add (abs_measureReal_sub_le_measureReal_symmDiff hA hC)
        (abs_measureReal_sub_le_measureReal_symmDiff hB hD)

/-- Mixing on a generating algebra extends to all completed events (`prop:mixing`). -/
theorem completed_mixing_of_algebra
    {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → Ω) (hT : MeasureTheory.MeasurePreserving T P P)
    (𝒜 : Set (Set Ω)) (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : m = MeasurableSpace.generateFrom 𝒜)
    (hmix : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
      Tendsto (fun n : ℕ => P (A ∩ (T^[n]) ⁻¹' B))
        atTop (𝓝 (P A * P B))) :
    ∀ A B : Set Ω, NullMeasurableSet A P → NullMeasurableSet B P →
      Tendsto (fun n : ℕ => P (A ∩ (T^[n]) ⁻¹' B))
        atTop (𝓝 (P A * P B)) := by
  intro A B hA hB
  -- Work with finite real probabilities, and return to extended probabilities at the end.
  apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  change Tendsto (fun n => P.real (A ∩ (T^[n]) ⁻¹' B)) atTop
    (𝓝 (P.real A * P.real B))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨C, hC, hAC⟩ := completed_event_approximation P 𝒜 h𝒜 hgen A hA (ε / 8) (by positivity)
  obtain ⟨D, hD, hBD⟩ := completed_event_approximation P 𝒜 h𝒜 hgen B hB (ε / 8) (by positivity)
  have hCm := (hgen ▸ MeasurableSpace.measurableSet_generateFrom hC).nullMeasurableSet (μ := P)
  have hDm := (hgen ▸ MeasurableSpace.measurableSet_generateFrom hD).nullMeasurableSet (μ := P)
  have hACr : P.real (A ∆ C) < ε / 8 := by
    exact (ENNReal.toReal_lt_of_lt_ofReal hAC)
  have hBDr : P.real (B ∆ D) < ε / 8 := by
    exact (ENNReal.toReal_lt_of_lt_ofReal hBD)
  have hlim := (ENNReal.tendsto_toReal
    (ENNReal.mul_ne_top (measure_ne_top P C) (measure_ne_top P D))).comp (hmix C hC D hD)
  rw [ENNReal.toReal_mul] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hi := intersection_error P A ((T^[n]) ⁻¹' B) C ((T^[n]) ⁻¹' D)
    hA (hB.preimage (hT.iterate n).quasiMeasurePreserving)
    hCm (hDm.preimage (hT.iterate n).quasiMeasurePreserving)
  have hp := product_error P C D A B hCm hDm hA hB
  have hpre : P.real (((T^[n]) ⁻¹' B) ∆ ((T^[n]) ⁻¹' D)) = P.real (B ∆ D) := by
    rw [← Set.preimage_symmDiff]
    exact (hT.iterate n).measureReal_preimage (hB.symmDiff hDm)
  rw [hpre] at hi
  rw [symmDiff_comm C A, symmDiff_comm D B] at hp
  have hcyl := hN n hn
  change |P.real (C ∩ (T^[n]) ⁻¹' D) - P.real C * P.real D| < ε / 2 at hcyl
  rw [Real.dist_eq]
  have htriangle := abs_sub_le (P.real (A ∩ (T^[n]) ⁻¹' B))
    (P.real (C ∩ (T^[n]) ⁻¹' D)) (P.real A * P.real B)
  have htriangle' := abs_sub_le (P.real (C ∩ (T^[n]) ⁻¹' D))
    (P.real C * P.real D) (P.real A * P.real B)
  linarith only [hi, hp, hcyl, htriangle, htriangle', hACr, hBDr]

/-- A fixed measure-preserving map preserves its completion (`sec:WNsetting`). -/
theorem MeasurePreserving.completion'
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → Ω}
    (hT : MeasureTheory.MeasurePreserving T P P) :
    @MeasureTheory.MeasurePreserving (NullMeasurableSpace Ω P) (NullMeasurableSpace Ω P)
      _ _ T P.completion P.completion :=
  MeasureTheory.MeasurePreserving.completion_self hT

end HermiteSobolev
