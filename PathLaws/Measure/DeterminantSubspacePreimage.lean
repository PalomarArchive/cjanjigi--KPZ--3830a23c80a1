module

public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set

namespace PathLaws

private theorem exists_separated_pos_measure_subsets {n : ℕ} (hn : 0 < n)
    (A : Set ℝ) (hA : MeasurableSet A) (hpos : 0 < volume A) :
    ∃ (B : Fin n → Set ℝ) (K δ : ℝ), 0 < K ∧ 0 < δ ∧
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x + δ < y) ∧
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Icc (-K) K ∧ 0 < volume (B i)) ∧
      (∀ i, B i ⊆ A) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ := volume.restrict A
  -- A nonzero nonatomic measure cannot have finite support.
  have hinf : μ.support.Infinite := by
    intro hfin
    have hzero : μ univ = 0 := by
      simpa only [union_compl_self] using
        measure_union_null (hfin.measure_zero μ) μ.measure_compl_support
    have hmass : μ univ = volume A := by simp only [μ, Measure.restrict_apply_univ]
    rw [hmass] at hzero
    exact hpos.ne' hzero
  -- Order finitely many distinct support points.
  obtain ⟨S, hS, hcard⟩ := hinf.exists_subset_card_eq n
  let c : Fin n → ℝ := S.orderEmbOfFin hcard
  have hc : StrictMono c := (S.orderEmbOfFin hcard).strictMono
  have hsupport (i : Fin n) : c i ∈ μ.support :=
    hS (S.orderEmbOfFin_mem hcard i)
  -- A common positive radius leaves a positive gap between the intervals.
  let gap : Fin n × Fin n → ℝ := fun p =>
    if p.1 < p.2 then (c p.2 - c p.1) / 4 else 1
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
  have hδ : 0 < δ := by
    apply (Finset.lt_inf'_iff Finset.univ_nonempty).2
    intro p _
    dsimp [gap]
    split_ifs with hp
    · exact div_pos (sub_pos.mpr (hc hp)) (by norm_num)
    · exact zero_lt_one
  have hgap (i j : Fin n) (hij : i < j) : 4 * δ ≤ c j - c i := by
    have hle : δ ≤ gap (i, j) := Finset.inf'_le _ (Finset.mem_univ _)
    dsimp [gap] at hle
    rw [ite_eq_left hij] at hle
    linarith only [hle]
  obtain ⟨M, hM⟩ := (Set.finite_range (fun i => |c i|)).bddAbove
  let K := |M| + δ + 1
  let B : Fin n → Set ℝ := fun i => A ∩ Ioo (c i - δ) (c i + δ)
  refine ⟨B, K, δ, ?_, hδ, ?_, ?_, ?_⟩
  · dsimp [K]
    linarith only [abs_nonneg M, hδ]
  · intro i j hij x hx y hy
    have hx' := hx.2.2
    have hy' := hy.2.1
    linarith only [hx', hy', hgap i j hij, hδ]
  · intro i
    refine ⟨hA.inter measurableSet_Ioo, ?_, ?_⟩
    · intro x hx
      have hci : |c i| ≤ M := hM (mem_range_self i)
      have hci' := le_abs_self (c i)
      have hci'' := neg_abs_le (c i)
      have hM' := le_abs_self M
      constructor <;> dsimp [K] <;>
        linarith only [hx.2.1, hx.2.2, hci, hci', hci'', hM']
    · have hneigh : Ioo (c i - δ) (c i + δ) ∈ nhds (c i) :=
        Ioo_mem_nhds (by linarith only [hδ]) (by linarith only [hδ])
      have hp := (Measure.mem_support_iff_forall (c i)).1 (hsupport i) _ hneigh
      rw [Measure.restrict_apply measurableSet_Ioo] at hp
      simpa only [B, inter_comm] using hp
  · intro i
    exact inter_subset_left

/-- The positive determinant integral test forces null preimages of proper subspaces.
This is the subspace step in the amended proof of `prop:KMG`(ii)–(iii). -/
theorem measure_preimage_submodule_eq_zero_of_pos_det_integral {n : ℕ} (hn : 0 < n)
    (v : ℝ → Fin n → ℝ) (hv : Measurable v)
    (htest : ∀ (B : Fin n → Set ℝ) (K δ : ℝ), 0 < K → 0 < δ →
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x + δ < y) →
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Icc (-K) K ∧ 0 < volume (B i)) →
      let d := fun w => Matrix.det (fun i j => v (w j) i)
      IntegrableOn d (Set.pi Set.univ B) (volume : Measure (Fin n → ℝ)) ∧
        0 < ∫ w in Set.pi Set.univ B, d w ∂(volume : Measure (Fin n → ℝ))) :
    ∀ H : Submodule ℝ (Fin n → ℝ), H ≠ ⊤ →
      volume (v ⁻¹' (H : Set (Fin n → ℝ))) = 0 := by
  classical
  intro H hH
  by_contra hnonzero
  let A := v ⁻¹' (H : Set (Fin n → ℝ))
  have hA : MeasurableSet A := H.closed_of_finiteDimensional.measurableSet.preimage hv
  -- Localize the positive preimage into separated bounded sets.
  obtain ⟨B, K, δ, hK, hδ, hsep, hB, hBA⟩ :=
    exists_separated_pos_measure_subsets hn A hA (pos_iff_ne_zero.mpr hnonzero)
  have hpositive := (htest B K δ hK hδ hsep hB).2
  -- All columns on this product lie in one proper subspace.
  have hdet (w : Fin n → ℝ) (hw : w ∈ Set.pi Set.univ B) :
      Matrix.det (fun i j => v (w j) i) = 0 := by
    by_contra hne
    have hlin : LinearIndependent ℝ (fun j => v (w j)) :=
      Matrix.linearIndependent_cols_of_det_ne_zero hne
    have hspan : Submodule.span ℝ (range (fun j => v (w j))) = ⊤ :=
      hlin.span_eq_top_of_card_eq_finrank' (by simp only [Fintype.card_fin, Module.finrank_pi])
    apply hH
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hBA j (hw j (mem_univ j))
  -- Its zero determinant integral contradicts the positive test.
  have hintegral : (∫ w in Set.pi Set.univ B,
      Matrix.det (fun i j => v (w j) i) ∂(volume : Measure (Fin n → ℝ))) = 0 := by
    calc
      _ = ∫ _w in Set.pi Set.univ B, (0 : ℝ) ∂(volume : Measure (Fin n → ℝ)) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi (fun i => (hB i).1)) hdet
      _ = 0 := integral_zero _ _
  rw [hintegral] at hpositive
  exact (lt_irrefl 0) hpositive

end PathLaws
