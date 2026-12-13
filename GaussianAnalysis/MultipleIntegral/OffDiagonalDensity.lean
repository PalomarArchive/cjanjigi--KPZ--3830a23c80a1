module

public import GaussianAnalysis.Measure.IndicatorApproximation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Constructions.Pi
import GaussianAnalysis.MultipleIntegral.FinitePartitions
import GaussianAnalysis.MultipleIntegral.RectangleDensity

/-! # Density of off-diagonal rectangle indicators

Small-cell partitions remove repeated coordinate labels, giving the off-diagonal
rectangle approximation for multiple Wiener–Itô integrals in [BI-6.1].
-/

@[expose] public section
namespace GaussianAnalysis

open MeasureTheory
open scoped ENNReal

/-- A rectangle in `T^k` whose sides lie in `U` and two of whose sides are `S a`, `S b` with
`a ≠ b` has product measure at most `μ (S a) * μ (S b) * (μ U + 1) ^ k`. -/
private lemma pi_univ_pi_le_two_sides {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [SigmaFinite μ] (k : ℕ) (a b : Fin k) (hab : a ≠ b) (S : Fin k → Set T) (U : Set T)
    (hSU : ∀ i, S i ⊆ U) :
    Measure.pi (fun _ : Fin k => μ) (Set.univ.pi S) ≤ μ (S a) * μ (S b) * (μ U + 1) ^ k := by
  classical
  rw [Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ (fun i => μ (S i)) (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ (fun i => μ (S i)) hb, ← mul_assoc]
  gcongr
  calc ∏ i ∈ (Finset.univ.erase a).erase b, μ (S i)
      ≤ (μ U + 1) ^ ((Finset.univ.erase a).erase b).card :=
        Finset.prod_le_pow_card _ _ _ fun i _ => (measure_mono (hSU i)).trans le_self_add
    _ ≤ (μ U + 1) ^ k :=
        pow_le_pow_right₀ le_add_self ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))

/-- A rectangle with sides of finite measure is approximated, up to a set of measure `O(η)`, by a
finite disjoint union of rectangles with pairwise disjoint sides. -/
private lemma exists_offDiagonal_approx {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [SigmaFinite μ] (hμ : ∀ s, MeasurableSet s → 0 < μ s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s) (k : ℕ)
    (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, μ (A i) ≠ ∞)
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ (W : Set (Fin k → T)) (hW : MeasurableSet W)
      (hWf : (Measure.pi (fun _ : Fin k => μ)) W ≠ ∞),
      W ⊆ Set.univ.pi A ∧
      (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A \ W) ≤
        (k : ℝ≥0∞) * k * ((μ (⋃ i, A i) + 1) ^ k * μ (⋃ i, A i)) * η ∧
      indicatorConstLp 2 hW hWf (1 : ℝ) ∈ Submodule.span ℝ
        {g : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) |
          ∃ (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i))
            (_ : ∀ i, μ (A i) ≠ ∞)
            (hAp : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A) ≠ ∞),
            Pairwise (Function.onFun Disjoint A) ∧
            g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)} := by
  classical
  have hUm : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  have hUf : μ (⋃ i, A i) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun i _ => hAf i) (measure_iUnion_fintype_le μ A)
  obtain ⟨n, C, hC, hCd, hCU⟩ :=
    exists_finite_measurable_partition μ hμ (⋃ i, A i) hUm hUf η hη
  have hsumC : ∑ j, μ (C j) = μ (⋃ i, A i) := by
    rw [← hCU, measure_iUnion hCd (fun j => (hC j).1), tsum_fintype]
  have hRAf : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A) ≠ ∞ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ => hAf i
  -- the rectangles indexed by a label for each coordinate
  have hRm : ∀ σ : Fin k → Fin n, MeasurableSet (Set.univ.pi fun i => A i ∩ C (σ i)) :=
    fun σ => MeasurableSet.univ_pi fun i => (hA i).inter (hC (σ i)).1
  have hRsub : ∀ σ : Fin k → Fin n, (Set.univ.pi fun i => A i ∩ C (σ i)) ⊆ Set.univ.pi A :=
    fun σ => Set.pi_mono fun i _ => Set.inter_subset_left
  have hRf : ∀ σ : Fin k → Fin n,
      (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi fun i => A i ∩ C (σ i)) ≠ ∞ :=
    fun σ => ne_top_of_le_ne_top hRAf (measure_mono (hRsub σ))
  have hRdisj : ∀ σ τ : Fin k → Fin n, σ ≠ τ →
      Disjoint (Set.univ.pi fun i => A i ∩ C (σ i)) (Set.univ.pi fun i => A i ∩ C (τ i)) := by
    intro σ τ hστ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hστ
    rw [Set.disjoint_left]
    intro x hxσ hxτ
    exact Set.disjoint_left.mp (hCd hi) (hxσ i (Set.mem_univ i)).2 (hxτ i (Set.mem_univ i)).2
  have hWsub : (⋃ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin n => Function.Injective σ),
      Set.univ.pi fun i => A i ∩ C (σ i)) ⊆ Set.univ.pi A :=
    Set.iUnion₂_subset fun σ _ => hRsub σ
  refine ⟨_, Finset.measurableSet_biUnion _ (fun σ _ => hRm σ),
    ne_top_of_le_ne_top hRAf (measure_mono hWsub), hWsub, ?_, ?_⟩
  · -- the rectangles with a repeated label cover the error and have small total measure
    have hcover : Set.univ.pi A \ (⋃ σ ∈ Finset.univ.filter
        (fun σ : Fin k → Fin n => Function.Injective σ), Set.univ.pi fun i => A i ∩ C (σ i)) ⊆
        ⋃ a, ⋃ b, (if a = b then ∅ else ⋃ j, Set.univ.pi
          (fun i => if i = a ∨ i = b then C j else ⋃ i', A i')) := by
      rintro x ⟨hxA, hxW⟩
      have hx : ∀ i, ∃ j, x i ∈ C j := fun i => by
        have h : x i ∈ ⋃ j, C j := hCU ▸ Set.mem_iUnion.mpr ⟨i, hxA i (Set.mem_univ i)⟩
        exact Set.mem_iUnion.mp h
      choose σ hσ using hx
      have hxR : x ∈ Set.univ.pi fun i => A i ∩ C (σ i) :=
        fun i _ => ⟨hxA i (Set.mem_univ i), hσ i⟩
      have hni : ¬ Function.Injective σ := fun hinj =>
        hxW (Set.mem_iUnion₂.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hinj⟩, hxR⟩)
      obtain ⟨a, b, hσab, hab⟩ := Function.not_injective_iff.mp hni
      refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, ?_⟩⟩
      simp only [hab, ite_false]
      refine Set.mem_iUnion.mpr ⟨σ a, fun i _ => ?_⟩
      by_cases hi : i = a ∨ i = b
      · simp only [hi, ite_true]
        rcases hi with rfl | rfl
        · exact hσ i
        · exact hσab ▸ hσ i
      · simp only [hi, ite_false]
        exact Set.mem_iUnion.mpr ⟨i, hxA i (Set.mem_univ i)⟩
    have hB : ∀ a b : Fin k, (Measure.pi (fun _ : Fin k => μ))
        (if a = b then ∅ else ⋃ j, Set.univ.pi
          (fun i => if i = a ∨ i = b then C j else ⋃ i', A i')) ≤
        (μ (⋃ i, A i) + 1) ^ k * μ (⋃ i, A i) * η := by
      intro a b
      by_cases hab : a = b
      · simp only [hab, ite_true, measure_empty]
        exact zero_le
      · simp only [hab, ite_false]
        calc (Measure.pi (fun _ : Fin k => μ)) (⋃ j, Set.univ.pi
              (fun i => if i = a ∨ i = b then C j else ⋃ i', A i'))
            ≤ ∑ j, (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi
              (fun i => if i = a ∨ i = b then C j else ⋃ i', A i')) :=
              measure_iUnion_fintype_le _ _
          _ ≤ ∑ j, μ (C j) * μ (C j) * (μ (⋃ i, A i) + 1) ^ k := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h := pi_univ_pi_le_two_sides μ k a b hab
                (fun i => if i = a ∨ i = b then C j else ⋃ i', A i') (⋃ i, A i)
                (fun i => by
                  by_cases hi : i = a ∨ i = b
                  · simp only [hi, ite_true]
                    exact (hC j).2.1
                  · simp only [hi, ite_false]
                    exact subset_rfl)
              simpa using h
          _ ≤ ∑ j, η * μ (C j) * (μ (⋃ i, A i) + 1) ^ k := by
              gcongr with j
              exact (hC j).2.2
          _ = (μ (⋃ i, A i) + 1) ^ k * μ (⋃ i, A i) * η := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hsumC]
              ring
    calc (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A \ (⋃ σ ∈ Finset.univ.filter
          (fun σ : Fin k → Fin n => Function.Injective σ), Set.univ.pi fun i => A i ∩ C (σ i)))
        ≤ (Measure.pi (fun _ : Fin k => μ)) (⋃ a, ⋃ b, (if a = b then ∅ else ⋃ j, Set.univ.pi
          (fun i => if i = a ∨ i = b then C j else ⋃ i', A i'))) := measure_mono hcover
      _ ≤ ∑ a, (Measure.pi (fun _ : Fin k => μ)) (⋃ b, (if a = b then ∅ else ⋃ j, Set.univ.pi
          (fun i => if i = a ∨ i = b then C j else ⋃ i', A i'))) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ a, ∑ b, (Measure.pi (fun _ : Fin k => μ)) (if a = b then ∅ else ⋃ j, Set.univ.pi
          (fun i => if i = a ∨ i = b then C j else ⋃ i', A i')) :=
          Finset.sum_le_sum fun a _ => measure_iUnion_fintype_le _ _
      _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, (μ (⋃ i, A i) + 1) ^ k * μ (⋃ i, A i) * η :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hB a b
      _ = (k : ℝ≥0∞) * k * ((μ (⋃ i, A i) + 1) ^ k * μ (⋃ i, A i)) * η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · -- the finite disjoint union of off-diagonal rectangles lies in the span
    have hmem : ∀ G : Finset (Fin k → Fin n),
        G ⊆ Finset.univ.filter (fun σ : Fin k → Fin n => Function.Injective σ) →
        ∀ (h1 : MeasurableSet (⋃ σ ∈ G, Set.univ.pi fun i => A i ∩ C (σ i)))
          (h2 : (Measure.pi (fun _ : Fin k => μ))
            (⋃ σ ∈ G, Set.univ.pi fun i => A i ∩ C (σ i)) ≠ ∞),
          indicatorConstLp 2 h1 h2 (1 : ℝ) ∈ Submodule.span ℝ
            {g : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) |
              ∃ (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i))
                (_ : ∀ i, μ (A i) ≠ ∞)
                (hAp : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A) ≠ ∞),
                Pairwise (Function.onFun Disjoint A) ∧
                g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)} := by
      intro G
      induction G using Finset.induction_on with
      | empty =>
        intro _ h1 h2
        rw [indicatorConstLp_congr_set (by simp) h1 MeasurableSet.empty h2 (by simp),
          indicatorConstLp_empty]
        exact Submodule.zero_mem _
      | insert σ G hσG ih =>
        intro hsub h1 h2
        have hσ : Function.Injective σ :=
          (Finset.mem_filter.mp (hsub (Finset.mem_insert_self σ G))).2
        have hG : G ⊆ Finset.univ.filter (fun σ : Fin k → Fin n => Function.Injective σ) :=
          (Finset.subset_insert σ G).trans hsub
        have hGm : MeasurableSet (⋃ τ ∈ G, Set.univ.pi fun i => A i ∩ C (τ i)) :=
          Finset.measurableSet_biUnion _ (fun τ _ => hRm τ)
        have hGf : (Measure.pi (fun _ : Fin k => μ))
            (⋃ τ ∈ G, Set.univ.pi fun i => A i ∩ C (τ i)) ≠ ∞ :=
          ne_top_of_le_ne_top hRAf (measure_mono (Set.iUnion₂_subset fun τ _ => hRsub τ))
        have hdisj : Disjoint (Set.univ.pi fun i => A i ∩ C (σ i))
            (⋃ τ ∈ G, Set.univ.pi fun i => A i ∩ C (τ i)) :=
          Set.disjoint_iUnion₂_right.mpr fun τ hτ =>
            hRdisj σ τ (fun h => hσG (h ▸ hτ))
        have hU := indicatorConstLp_disjoint_union (p := 2)
          (μ := Measure.pi (fun _ : Fin k => μ)) (hRm σ) hGm (hRf σ) hGf hdisj (1 : ℝ)
        rw [indicatorConstLp_congr_set (Finset.set_biUnion_insert σ G _) h1
          ((hRm σ).union hGm) h2 (measure_union_ne_top (hRf σ) hGf), hU]
        refine Submodule.add_mem _ (Submodule.subset_span ?_) (ih hG hGm hGf)
        refine ⟨fun i => A i ∩ C (σ i), fun i => (hA i).inter (hC (σ i)).1,
          fun i => ne_top_of_le_ne_top (hAf i) (measure_mono Set.inter_subset_left),
          hRf σ, ?_, rfl⟩
        intro i i' hii'
        exact (hCd (hσ.ne hii')).mono Set.inter_subset_right Set.inter_subset_right
    exact hmem _ subset_rfl _ _

/-- Pairwise disjoint finite-measure rectangle indicators span a dense subspace of L²
for an atomless σ-finite measure, as used in [BI-6.1]. -/
theorem dense_span_offDiagonal_indicator {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SigmaFinite μ] (hμ : ∀ s, MeasurableSet s → 0 < μ s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s) (k : ℕ) :
    Dense (Submodule.span ℝ
      {g : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) |
        ∃ (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i))
          (_ : ∀ i, μ (A i) ≠ ∞)
          (hAp : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A) ≠ ∞),
          Pairwise (Function.onFun Disjoint A) ∧
          g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)} :
      Set (Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hR := dense_span_rectangle_indicator μ k
  rw [Submodule.dense_iff_topologicalClosure_eq_top] at hR
  rw [eq_top_iff, ← hR]
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rw [Submodule.span_le]
  rintro g ⟨A, hA, hAf, hAp, rfl⟩
  have hUf : μ (⋃ i, A i) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun i _ => hAf i) (measure_iUnion_fintype_le μ A)
  have hc : (k : ℝ≥0∞) * k * ((μ (⋃ i, A i) + 1) ^ k * μ (⋃ i, A i)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (ENNReal.natCast_ne_top k))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨hUf, ENNReal.one_ne_top⟩))
        hUf)
  choose W hW hWf hWsub hWerr hWmem using fun m : ℕ =>
    exists_offDiagonal_approx μ hμ k A hA hAf ((m : ℝ≥0∞)⁻¹)
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top m))
  have hup : Filter.Tendsto (fun m : ℕ =>
      (k : ℝ≥0∞) * k * ((μ (⋃ i, A i) + 1) ^ k * μ (⋃ i, A i)) * (m : ℝ≥0∞)⁻¹)
      Filter.atTop (nhds 0) := by
    have h := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hc)
    rwa [mul_zero] at h
  have hlim : Filter.Tendsto (fun m => (Measure.pi (fun _ : Fin k => μ))
      (symmDiff (W m) (Set.univ.pi A))) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => zero_le) (fun m => ?_)
    rw [symmDiff_of_le (hWsub m)]
    exact hWerr m
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (tendsto_indicatorConstLp_set (hs := MeasurableSet.univ_pi hA) (hμs := hAp)
      ENNReal.ofNat_ne_top hlim)
    (Filter.Eventually.of_forall fun m => Submodule.le_topologicalClosure _ (hWmem m))

end GaussianAnalysis
end
