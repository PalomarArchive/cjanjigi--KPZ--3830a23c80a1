module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Finite measurable partitions with small cells

The measurable splitting property gives finite partitions of a finite-measure
set into cells of arbitrarily small measure, as used in [BI-6.1].
-/

@[expose] public section
namespace GaussianAnalysis

open MeasureTheory
open scoped ENNReal

/-- Under the splitting hypothesis, every measurable set of finite positive measure contains a
measurable subset of positive measure at most half as large. -/
private lemma exists_subset_two_mul_le {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (hμ : ∀ s, MeasurableSet s → 0 < μ s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (A : Set T) (hA : MeasurableSet A) (hAf : μ A ≠ ∞) (hApos : 0 < μ A) :
    ∃ D ⊆ A, MeasurableSet D ∧ 0 < μ D ∧ 2 * μ D ≤ μ A := by
  obtain ⟨t, htA, htm, htpos, htlt⟩ := hμ A hA hApos
  have htf : μ t ≠ ∞ := ne_top_of_le_ne_top hAf (measure_mono htA)
  have hsplit : μ (A \ t) + μ t = μ A := by
    have h := measure_sdiff_add_inter (μ := μ) A htm
    rwa [Set.inter_eq_right.mpr htA] at h
  by_cases h2 : 2 * μ t ≤ μ A
  · exact ⟨t, htA, htm, htpos, h2⟩
  · push Not at h2
    refine ⟨A \ t, Set.sdiff_subset, hA.diff htm, ?_, ?_⟩
    · by_contra hzero
      push Not at hzero
      have h0 : μ (A \ t) = 0 := le_antisymm hzero bot_le
      rw [h0, zero_add] at hsplit
      exact htlt.ne hsplit
    · have hlt : μ (A \ t) < μ t := by
        rw [← ENNReal.add_lt_add_iff_right htf, hsplit, ← two_mul]
        exact h2
      calc 2 * μ (A \ t) = μ (A \ t) + μ (A \ t) := two_mul _
        _ ≤ μ (A \ t) + μ t := by gcongr
        _ = μ A := hsplit

/-- Under the splitting hypothesis, every measurable set of finite positive measure contains a
measurable subset of positive measure at most `ε`, for any `ε > 0`. -/
private lemma exists_subset_measure_le {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (hμ : ∀ s, MeasurableSet s → 0 < μ s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (ε : ℝ≥0∞) (hε : 0 < ε)
    (A : Set T) (hA : MeasurableSet A) (hAf : μ A ≠ ∞) (hApos : 0 < μ A) :
    ∃ D ⊆ A, MeasurableSet D ∧ 0 < μ D ∧ μ D ≤ ε := by
  have hiter : ∀ m : ℕ, ∃ D ⊆ A, MeasurableSet D ∧ 0 < μ D ∧ 2 ^ m * μ D ≤ μ A := by
    intro m
    induction m with
    | zero => exact ⟨A, subset_rfl, hA, hApos, by simp⟩
    | succ m ih =>
      obtain ⟨D, hDA, hDm, hDpos, hDle⟩ := ih
      have hDf : μ D ≠ ∞ := ne_top_of_le_ne_top hAf (measure_mono hDA)
      obtain ⟨D', hD'D, hD'm, hD'pos, hD'le⟩ :=
        exists_subset_two_mul_le μ hμ D hDm hDf hDpos
      refine ⟨D', hD'D.trans hDA, hD'm, hD'pos, ?_⟩
      calc 2 ^ (m + 1) * μ D' = 2 ^ m * (2 * μ D') := by rw [pow_succ, mul_assoc]
        _ ≤ 2 ^ m * μ D := mul_le_mul_of_nonneg_left hD'le bot_le
        _ ≤ μ A := hDle
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hAf
  obtain ⟨D, hDA, hDm, hDpos, hDle⟩ := hiter n
  refine ⟨D, hDA, hDm, hDpos, ?_⟩
  by_contra hgt
  push Not at hgt
  have hn2 : (n : ℝ≥0∞) ≤ 2 ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have : μ A < μ A :=
    calc μ A < n * ε := hn
      _ ≤ 2 ^ n * ε := mul_le_mul_left hn2 ε
      _ ≤ 2 ^ n * μ D := mul_le_mul_of_nonneg_left hgt.le bot_le
      _ ≤ μ A := hDle
  exact this.false

/-- The splitting property yields a finite measurable partition with cell measures
at most `ε`, as used in [BI-6.1]. -/
theorem exists_finite_measurable_partition {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (hμ : ∀ s, MeasurableSet s → 0 < μ s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (s : Set T) (hs : MeasurableSet s) (hfin : μ s ≠ ∞)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (n : ℕ) (C : Fin n → Set T),
      (∀ i, MeasurableSet (C i) ∧ C i ⊆ s ∧ μ (C i) ≤ ε) ∧
      Pairwise (Function.onFun Disjoint C) ∧ (⋃ i, C i) = s := by
  -- Step 1: a countable family of small sets covering `s` up to a null set.
  let good : Set (Set T) := {B | MeasurableSet B ∧ B ⊆ s ∧ μ B ≤ ε}
  let 𝒰 : Set (Set T) := {U | ∃ 𝒞 : Set (Set T), 𝒞.Countable ∧ 𝒞 ⊆ good ∧ U = ⋃₀ 𝒞}
  have hne : (μ '' 𝒰).Nonempty :=
    ⟨μ ∅, ∅, ⟨∅, Set.countable_empty, Set.empty_subset _, Set.sUnion_empty.symm⟩, rfl⟩
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hne (OrderTop.bddAbove _)
  choose U hU hUu using huS
  choose 𝒞 h𝒞c h𝒞g h𝒞U using hU
  let 𝒞s : Set (Set T) := ⋃ n, 𝒞 n
  have h𝒞sc : 𝒞s.Countable := Set.countable_iUnion h𝒞c
  have h𝒞sg : 𝒞s ⊆ good := Set.iUnion_subset h𝒞g
  have hUs𝒰 : ⋃₀ 𝒞s ∈ 𝒰 := ⟨𝒞s, h𝒞sc, h𝒞sg, rfl⟩
  have hUsm : MeasurableSet (⋃₀ 𝒞s) := MeasurableSet.sUnion h𝒞sc fun B hB => (h𝒞sg hB).1
  have hUss : ⋃₀ 𝒞s ⊆ s := Set.sUnion_subset fun B hB => (h𝒞sg hB).2.1
  have hUsf : μ (⋃₀ 𝒞s) ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hUss)
  have hmax : ∀ V ∈ 𝒰, μ V ≤ μ (⋃₀ 𝒞s) := by
    intro V hV
    have h1 : μ V ≤ sSup (μ '' 𝒰) := le_sSup (Set.mem_image_of_mem μ hV)
    have h2 : sSup (μ '' 𝒰) ≤ μ (⋃₀ 𝒞s) := by
      refine le_of_tendsto' hu fun n => ?_
      rw [← hUu n, h𝒞U n]
      exact measure_mono (Set.sUnion_mono (Set.subset_iUnion 𝒞 n))
    exact h1.trans h2
  -- Step 2: the remainder is null.
  have hnull : μ (s \ ⋃₀ 𝒞s) = 0 := by
    by_contra hpos
    have hpos' : 0 < μ (s \ ⋃₀ 𝒞s) := pos_iff_ne_zero.mpr hpos
    obtain ⟨D, hDsub, hDm, hDpos, hDle⟩ := exists_subset_measure_le μ hμ ε hε (s \ ⋃₀ 𝒞s)
      (hs.diff hUsm) (ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)) hpos'
    have hDgood : D ∈ good := ⟨hDm, hDsub.trans Set.sdiff_subset, hDle⟩
    have hV : ⋃₀ (𝒞s ∪ {D}) ∈ 𝒰 :=
      ⟨𝒞s ∪ {D}, h𝒞sc.union (Set.countable_singleton D),
        Set.union_subset h𝒞sg (Set.singleton_subset_iff.mpr hDgood), rfl⟩
    have hdisj : Disjoint (⋃₀ 𝒞s) D :=
      (Set.disjoint_sdiff_right (s := ⋃₀ 𝒞s) (t := s)).mono_right hDsub
    have hmeas : μ (⋃₀ (𝒞s ∪ {D})) = μ (⋃₀ 𝒞s) + μ D := by
      rw [Set.sUnion_union, Set.sUnion_singleton, measure_union hdisj hDm]
    have hle := hmax _ hV
    rw [hmeas] at hle
    exact (ENNReal.lt_add_right hUsf hDpos.ne').not_ge hle
  -- Step 3: enumerate the family.
  have h𝒞e : (𝒞s ∪ {∅}).Countable := h𝒞sc.union (Set.countable_singleton ∅)
  obtain ⟨f, hf⟩ := h𝒞e.exists_eq_range ⟨∅, Or.inr rfl⟩
  have hfgood : ∀ j, f j ∈ good := by
    intro j
    have hj : f j ∈ 𝒞s ∪ {∅} := hf ▸ Set.mem_range_self j
    rcases hj with hj | hj
    · exact h𝒞sg hj
    · rw [Set.mem_singleton_iff.mp hj]
      exact ⟨MeasurableSet.empty, Set.empty_subset _, by simp⟩
  have hfU : ⋃ j, f j = ⋃₀ 𝒞s := by
    rw [← Set.sUnion_range, ← hf, Set.sUnion_union, Set.sUnion_singleton, Set.union_empty]
  -- Step 4: a finite stage leaves a remainder of measure less than `ε`.
  have haccm : ∀ N, MeasurableSet (Set.accumulate f N) := fun N => by
    rw [Set.accumulate_def]
    exact MeasurableSet.biUnion (Set.to_countable _) fun j _ => (hfgood j).1
  have haccs : ∀ N, Set.accumulate f N ⊆ s := fun N =>
    Set.iUnion₂_subset fun j _ => (hfgood j).2.1
  have htend : Filter.Tendsto (fun N => μ (s \ Set.accumulate f N)) Filter.atTop (nhds 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun N => s \ Set.accumulate f N)
      (fun N => (hs.diff (haccm N)).nullMeasurableSet)
      (fun m n hmn => Set.sdiff_subset_sdiff_right (Set.monotone_accumulate hmn))
      ⟨0, ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)⟩
    have hinter : ⋂ N, s \ Set.accumulate f N = s \ ⋃₀ 𝒞s := by
      rw [← Set.sdiff_iUnion, Set.iUnion_accumulate, hfU]
    rw [hinter, hnull] at h
    exact h
  obtain ⟨N, hN⟩ := (htend.eventually_lt_const hε).exists
  -- Step 5: assemble a finite partition indexed by a finite type.
  let Part : Set T → Prop := fun X => ∃ (ι : Type) (_ : Fintype ι) (C : ι → Set T),
    (∀ i, MeasurableSet (C i) ∧ C i ⊆ X ∧ μ (C i) ≤ ε) ∧
      Pairwise (Function.onFun Disjoint C) ∧ (⋃ i, C i) = X
  have hsingle : ∀ X, MeasurableSet X → μ X ≤ ε → Part X := by
    intro X hX hXε
    refine ⟨Unit, inferInstance, fun _ => X, fun _ => ⟨hX, subset_rfl, hXε⟩, ?_, ?_⟩
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · exact Set.iUnion_const X
  have happend : ∀ X Y, Disjoint X Y → Part X → Part Y → Part (X ∪ Y) := by
    rintro X Y hXY ⟨ι, hι, C, hC, hCd, hCu⟩ ⟨κ, hκ, D, hD, hDd, hDu⟩
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim C D, ?_, ?_, ?_⟩
    · rintro (i | j)
      · exact ⟨(hC i).1, (hC i).2.1.trans Set.subset_union_left, (hC i).2.2⟩
      · exact ⟨(hD j).1, (hD j).2.1.trans Set.subset_union_right, (hD j).2.2⟩
    · rintro (i | j) (i' | j') hne
      · exact hCd fun h => hne (congrArg Sum.inl h)
      · exact hXY.mono (hC i).2.1 (hD j').2.1
      · exact hXY.symm.mono (hD j).2.1 (hC i').2.1
      · exact hDd fun h => hne (congrArg Sum.inr h)
    · rw [Set.iUnion_sum]
      exact congrArg₂ (· ∪ ·) hCu hDu
  have hacc : ∀ M, Part (Set.accumulate f M) := by
    intro M
    induction M with
    | zero =>
      rw [Set.accumulate_zero_nat]
      exact hsingle _ (hfgood 0).1 (hfgood 0).2.2
    | succ M ih =>
      rw [Set.accumulate_succ, ← Set.union_sdiff_self]
      exact happend _ _ Set.disjoint_sdiff_right ih
        (hsingle _ ((hfgood (M + 1)).1.diff (haccm M))
          ((measure_mono Set.sdiff_subset).trans (hfgood (M + 1)).2.2))
  have hPs : Part s := by
    have h := happend _ _ Set.disjoint_sdiff_right (hacc N)
      (hsingle _ (hs.diff (haccm N)) hN.le)
    rwa [Set.union_sdiff_cancel (haccs N)] at h
  -- Step 6: reindex by `Fin n`.
  obtain ⟨ι, hι, C, hC, hCd, hCu⟩ := hPs
  refine ⟨Fintype.card ι, fun i => C ((Fintype.equivFin ι).symm i), fun i => hC _, ?_, ?_⟩
  · intro i j hij
    exact hCd ((Fintype.equivFin ι).symm.injective.ne hij)
  · rw [← hCu]
    exact (Fintype.equivFin ι).symm.surjective.iUnion_comp C

end GaussianAnalysis
end
