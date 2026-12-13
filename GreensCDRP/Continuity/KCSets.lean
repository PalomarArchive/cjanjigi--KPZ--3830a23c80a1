module

import Mathlib.Tactic
import Mathlib.Data.Set.Countable

public import GreensCDRP.Continuity.KCDefs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# KC-05: basic facts about `kolmogorovChentsovIndexSet` and `kolmogorovChentsovDyadicSet`

Interface of helper item KC-05.

Run 040: `mem_kcEdgeBox_of_kcPt_mem` no longer takes the lower-endpoint hypothesis `h`. The
upper endpoint alone gives the conclusion (Run 037 escalation).
-/

public section

namespace GreensCDRP

open MeasureTheory

theorem kcDyadicSet_subset_kcIndexSet (m : ℕ) (δ : ℝ) : kolmogorovChentsovDyadicSet m δ ⊆ kolmogorovChentsovIndexSet m δ :=
  by
  intro x hx
  exact (mem_kcDyadicSet_iff.mp hx).1

/-- Every coordinate of a point of `kolmogorovChentsovIndexSet m δ` lies in `[0, 1]` (no sign condition on `δ`
is needed: `r^{d-1} ≤ r^{d-1} + δ` is a conjunct of the set). -/
theorem mem_Icc_of_mem_kcIndexSet {m : ℕ} {δ : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : x ∈ kolmogorovChentsovIndexSet m δ) (i : Fin (m + 2)) : x i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [kolmogorovChentsovIndexSet, Set.mem_ofPred_eq] at hx
  rcases fin_cases_kc i with ⟨j, rfl⟩ | rfl | rfl
  · exact hx.1 j
  · constructor <;> linarith [hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
  · constructor <;> linarith [hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]

theorem abs_sub_le_one_of_mem_kcIndexSet {m : ℕ} {δ : ℝ} {x y : Fin (m + 2) → ℝ}
    (hx : x ∈ kolmogorovChentsovIndexSet m δ) (hy : y ∈ kolmogorovChentsovIndexSet m δ) (i : Fin (m + 2)) :
    |x i - y i| ≤ 1 := by
  have hxI := mem_Icc_of_mem_kcIndexSet hx i
  have hyI := mem_Icc_of_mem_kcIndexSet hy i
  rw [abs_le]
  constructor <;> linarith [hxI.1, hxI.2, hyI.1, hyI.2]

theorem convex_kcIndexSet (m : ℕ) (δ : ℝ) : Convex ℝ (kolmogorovChentsovIndexSet m δ) := by
  intro x hx y hy a b ha hb hab
  simp only [kolmogorovChentsovIndexSet, Set.mem_ofPred_eq] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1)
  · nlinarith [mul_le_mul_of_nonneg_left (hx.1 i).2 ha, mul_le_mul_of_nonneg_left (hy.1 i).2 hb]
  · exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1)
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2.1 ha, mul_le_mul_of_nonneg_left hy.2.2.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2.2.1 ha, mul_le_mul_of_nonneg_left hy.2.2.2.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2.2.2 hb]

theorem countable_kcDyadicSet (m : ℕ) (δ : ℝ) : (kolmogorovChentsovDyadicSet m δ).Countable := by
  apply (Set.countable_iUnion (fun n : ℕ => Set.countable_range (kcPt m (fun _ => n)))).mono
  intro x hx
  obtain ⟨_, n, k, _, rfl⟩ := mem_kcDyadicSet_iff.mp hx
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_range_self k⟩

theorem countable_coe_kcDyadicSet (m : ℕ) (δ : ℝ) : Countable ↥(kolmogorovChentsovDyadicSet m δ) := by
  exact (countable_kcDyadicSet m δ).to_subtype

theorem countable_kcDyadic_subtype (m : ℕ) (δ : ℝ) :
    Countable {s : ↥(kolmogorovChentsovIndexSet m δ) // s.1 ∈ kolmogorovChentsovDyadicSet m δ} := by
  have := countable_coe_kcDyadicSet m δ
  exact Function.Injective.countable (f := fun s => (⟨s.1.1, s.2⟩ : ↥(kolmogorovChentsovDyadicSet m δ)))
    (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥(kolmogorovChentsovDyadicSet m δ) => z.1) h)))

/-- Level lifting: a dyadic point is a grid point of every sufficiently fine uniform level. -/
theorem exists_level_ge_of_mem_kcDyadicSet {m : ℕ} {δ : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : x ∈ kolmogorovChentsovDyadicSet m δ) (N : ℕ) :
    ∃ n ≥ N, ∃ k : Fin (m + 2) → ℕ, x = kcPt m (fun _ => n) k := by
  obtain ⟨_, n, k, _, rfl⟩ := mem_kcDyadicSet_iff.mp hx
  refine ⟨n + N, Nat.le_add_left N n, fun i => k i * 2 ^ N, ?_⟩
  funext i
  simp only [kcPt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

/-- D5: the dyadic subdivision points of a segment between two dyadic points are dyadic. -/
theorem segment_mem_kcDyadicSet {m : ℕ} {δ : ℝ} {r s : Fin (m + 2) → ℝ}
    (hr : r ∈ kolmogorovChentsovDyadicSet m δ) (hs : s ∈ kolmogorovChentsovDyadicSet m δ) (N j : ℕ) (hj : j ≤ 2 ^ N) :
    (fun i => r i + (j : ℝ) / 2 ^ N * (s i - r i)) ∈ kolmogorovChentsovDyadicSet m δ := by
  obtain ⟨nr, _, kr, hkr⟩ := exists_level_ge_of_mem_kcDyadicSet hr 0
  obtain ⟨n, hn, ks, hks⟩ := exists_level_ge_of_mem_kcDyadicSet hs nr
  have hrlift : r = kcPt m (fun _ => n) (fun i => kr i * 2 ^ (n - nr)) := by
    rw [hkr]
    funext i
    have hp : (2 : ℝ) ^ n = 2 ^ nr * 2 ^ (n - nr) := by rw [← pow_add, Nat.add_sub_of_le hn]
    simp only [kcPt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hp]
    field_simp
  have ht0 : 0 ≤ (j : ℝ) / 2 ^ N := by positivity
  have ht1 : (j : ℝ) / 2 ^ N ≤ 1 := by
    apply (div_le_one (by positivity)).2
    exact_mod_cast hj
  have hI : (fun i => r i + (j : ℝ) / 2 ^ N * (s i - r i)) ∈ kolmogorovChentsovIndexSet m δ := by
    have hc := convex_kcIndexSet m δ (kcDyadicSet_subset_kcIndexSet m δ hr)
      (kcDyadicSet_subset_kcIndexSet m δ hs) (sub_nonneg.mpr ht1) ht0 (by ring : (1 - (j : ℝ) / 2 ^ N) + (j : ℝ) / 2 ^ N = 1)
    convert hc using 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let k : Fin (m + 2) → ℕ := fun i => (2 ^ N - j) * (kr i * 2 ^ (n - nr)) + j * ks i
  have heq : (fun i => r i + (j : ℝ) / 2 ^ N * (s i - r i)) = kcPt m (fun _ => n + N) k := by
    rw [hrlift, hks]
    funext i
    dsimp [kcPt, k]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
    ring
  apply mem_kcDyadicSet_iff.mpr
  refine ⟨hI, n + N, k, fun i => ?_, heq⟩
  have hI' := hI
  rw [heq] at hI'
  have hu := (mem_Icc_of_mem_kcIndexSet hI' i).2
  have hbound : (k i : ℝ) ≤ (2 : ℝ) ^ (n + N) := (div_le_one (by positivity)).mp hu
  exact_mod_cast hbound

/-- Grid points of `kolmogorovChentsovIndexSet` are dyadic. -/
theorem kcPt_mem_kcDyadicSet {m : ℕ} {δ : ℝ} {l k : Fin (m + 2) → ℕ}
    (h : kcPt m l k ∈ kolmogorovChentsovIndexSet m δ) : kcPt m l k ∈ kolmogorovChentsovDyadicSet m δ := by
  let n := Finset.univ.sup l
  have hl : ∀ i, l i ≤ n := fun i => Finset.le_sup (Finset.mem_univ i)
  let k' : Fin (m + 2) → ℕ := fun i => k i * 2 ^ (n - l i)
  have heq : kcPt m l k = kcPt m (fun _ => n) k' := by
    funext i
    have hp : (2 : ℝ) ^ n = 2 ^ l i * 2 ^ (n - l i) := by rw [← pow_add, Nat.add_sub_of_le (hl i)]
    simp only [kcPt, k', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hp]
    field_simp
  apply mem_kcDyadicSet_iff.mpr
  refine ⟨h, n, k', fun i => ?_, heq⟩
  have hu := (mem_Icc_of_mem_kcIndexSet h i).2
  rw [heq] at hu
  have hbound : (k' i : ℝ) ≤ (2 : ℝ) ^ n := (div_le_one (by positivity)).mp hu
  exact_mod_cast hbound

theorem mem_kcBox_of_kcPt_mem {m : ℕ} {δ : ℝ} {l k : Fin (m + 2) → ℕ}
    (h : kcPt m l k ∈ kolmogorovChentsovIndexSet m δ) : k ∈ kcBox m l := by
  rw [mem_kcBox]
  intro i
  have hu := (mem_Icc_of_mem_kcIndexSet h i).2
  have hbound : (k i : ℝ) ≤ (2 : ℝ) ^ l i := (div_le_one (by positivity)).mp hu
  exact_mod_cast hbound

theorem mem_kcEdgeBox_of_kcPt_mem {m : ℕ} {δ : ℝ} {l k : Fin (m + 2) → ℕ} {i : Fin (m + 2)}
    (h' : kcPt m l (Function.update k i (k i + 1)) ∈ kolmogorovChentsovIndexSet m δ) :
    k ∈ kcEdgeBox m l i := by
  classical
  have hb := mem_kcBox.mp (mem_kcBox_of_kcPt_mem h')
  rw [mem_kcEdgeBox]
  have hi : k i + 1 ≤ 2 ^ l i := by simpa using hb i
  refine ⟨by omega, fun j => ?_⟩
  by_cases hj : j = i
  · subst j; omega
  · simpa [Function.update_of_ne hj] using hb j

theorem measurable_kcExtend {m : ℕ} {δ : ℝ} {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S} (hX : ∀ r, Measurable (X r))
    (x₀ : ↥(kolmogorovChentsovDyadicSet m δ)) (x : Fin (m + 2) → ℝ) : Measurable (kcExtend X x₀ x) := by
  classical
  unfold kcExtend
  split_ifs <;> exact hX _

theorem measurable_edist_kcExtend {m : ℕ} {δ : ℝ} {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S} (hX : ∀ r, Measurable (X r)) (x₀ : ↥(kolmogorovChentsovDyadicSet m δ))
    (x y : Fin (m + 2) → ℝ) :
    Measurable fun ω => edist (kcExtend X x₀ x ω) (kcExtend X x₀ y ω) := by
  exact (measurable_kcExtend hX x₀ x).edist (measurable_kcExtend hX x₀ y)

end GreensCDRP

end
