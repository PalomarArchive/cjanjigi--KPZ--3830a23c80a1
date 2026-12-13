module

public import GreensCDRP.Frozen.Assumptions.DyadicPoints
public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovDyadicSet
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions
import Mathlib.Tactic
import GreensCDRP.Continuity.KCSets

/-!
# Run 057 item BC: ordered boxes as Kolmogorov-Chentsov charts

The box `|coordinate| ≤ 2^n` in the ordered quadruples times `ℝ` is homeomorphic to the
Kolmogorov-Chentsov index set `kolmogorovChentsovIndexSet 3 0` by an explicit affine chart, and the chart matches
the dyadic points of the two sides exactly.

Origin: Run 055 (R3, field assembly); intake audit T (Run 057), which supplied the calibration.
-/

public section

namespace GreensCDRP

/-- The affine map `x ↦ -2ⁿ + 2·2ⁿ·x` preserves and reflects dyadic rationals. -/
private theorem isDyadic_affine_iff (n : ℕ) (x : ℝ) :
    (∃ k : ℤ, ∃ m : ℕ, -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * x = (k : ℝ) / 2 ^ m) ↔
      ∃ k : ℤ, ∃ m : ℕ, x = (k : ℝ) / 2 ^ m := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  constructor
  · rintro ⟨k, m, h⟩
    refine ⟨k + 2 ^ (n + m), m + n + 1, ?_⟩
    have hx : x = ((k : ℝ) / 2 ^ m + 2 ^ n) / (2 * 2 ^ n) := by
      rw [← h]
      field_simp
      ring
    rw [hx]
    push_cast
    field_simp
    ring
  · rintro ⟨k, m, rfl⟩
    refine ⟨-2 ^ (n + m) + 2 ^ (n + 1) * k, m, ?_⟩
    push_cast
    field_simp
    ring

private theorem mem_dyadic_five_iff (v : Fin 5 → ℝ) :
    v ∈ dyadicPoints 5 ↔ ∀ i, ∃ k : ℤ, ∃ m : ℕ, v i = (k : ℝ) / 2 ^ m := by
  constructor
  · rintro ⟨k, m, h⟩ i
    exact ⟨k i, m i, h i⟩
  · intro h
    choose k m hkm using h
    exact ⟨k, m, hkm⟩

private theorem mem_kcDyadicSet_three_iff {r : Fin 5 → ℝ} (hr : r ∈ kolmogorovChentsovIndexSet 3 0) :
    r ∈ kolmogorovChentsovDyadicSet 3 0 ↔ ∀ i, ∃ k : ℤ, ∃ m : ℕ, r i = (k : ℝ) / 2 ^ m := by
  constructor
  · intro h i
    obtain ⟨N, k, -, hk, -⟩ := Set.mem_iUnion.1 h
    refine ⟨(k i : ℤ), N, ?_⟩
    rw [hk, zpow_neg, zpow_natCast, Int.cast_natCast, div_eq_mul_inv]
  · intro h
    choose k m hkm using h
    have hmN : ∀ i, m i ≤ ∑ j, m j := fun i =>
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    have hz : ∀ i, r i = ((k i * 2 ^ (∑ j, m j - m i) : ℤ) : ℝ) / 2 ^ (∑ j, m j) := by
      intro i
      have hp : (2 : ℝ) ^ (∑ j, m j) = 2 ^ m i * 2 ^ (∑ j, m j - m i) := by
        rw [← pow_add, Nat.add_sub_cancel' (hmN i)]
      rw [hkm i, hp]
      push_cast
      field_simp
    have hpos : (0 : ℝ) < 2 ^ (∑ j, m j) := by positivity
    have h0 : ∀ i, 0 ≤ k i * 2 ^ (∑ j, m j - m i) := by
      intro i
      have h1 := (mem_Icc_of_mem_kcIndexSet hr i).1
      rw [hz i] at h1
      have h2 : (0 : ℝ) ≤ ((k i * 2 ^ (∑ j, m j - m i) : ℤ) : ℝ) :=
        (div_nonneg_iff.1 h1).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hpos)
      exact_mod_cast h2
    refine Set.mem_iUnion.2 ⟨∑ j, m j, fun i => (k i * 2 ^ (∑ j, m j - m i)).toNat,
      fun i => ?_, ?_, hr⟩
    · have h1 := (mem_Icc_of_mem_kcIndexSet hr i).2
      rw [hz i, div_le_one hpos] at h1
      refine Int.toNat_le.2 ?_
      push_cast
      exact_mod_cast h1
    · funext i
      rw [hz i, zpow_neg, zpow_natCast, ← Int.cast_natCast, Int.toNat_of_nonneg (h0 i),
        div_eq_mul_inv]

theorem exists_ordered_box_kc_homeomorph (n : ℕ) :
    ∃ e : ↥(kolmogorovChentsovIndexSet 3 0) ≃ₜ
        ↥{q : ↥timeOrderedQuadruples × ℝ |
          |q.1.1.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.1| ≤ (2 : ℝ) ^ n ∧
          |q.1.1.2.2.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.2.2| ≤ (2 : ℝ) ^ n ∧
          |q.2| ≤ (2 : ℝ) ^ n},
      (∀ r,
        (e r).1.1.1 =
          (-(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 3,
            -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 0,
            -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 4,
            -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 1) ∧
          (e r).1.2 = -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 2) ∧
      (∀ r,
        (let q := (e r).1
         ![q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, q.1.1.2.2.2, q.2] ∈ dyadicPoints 5) ↔
          r.1 ∈ kolmogorovChentsovDyadicSet 3 0) := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hI : ∀ r : ↥(kolmogorovChentsovIndexSet 3 0), ∀ i, r.1 i ∈ Set.Icc (0 : ℝ) 1 :=
    fun r i => mem_Icc_of_mem_kcIndexSet r.2 i
  have habs : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      |-(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * x| ≤ (2 : ℝ) ^ n := by
    intro x hx
    rw [abs_le]
    constructor <;> nlinarith [hx.1, hx.2]
  have hunit : ∀ c : ℝ, |c| ≤ (2 : ℝ) ^ n → (c + 2 ^ n) / (2 * 2 ^ n) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c hc
    rw [abs_le] at hc
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]
      linarith
  have h34 : ∀ r : ↥(kolmogorovChentsovIndexSet 3 0), r.1 3 ≤ r.1 4 := by
    intro r
    have h := r.2.2.2.2.1
    simp only [add_zero] at h
    exact h
  let F : ↥(kolmogorovChentsovIndexSet 3 0) →
      ↥{q : ↥timeOrderedQuadruples × ℝ |
          |q.1.1.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.1| ≤ (2 : ℝ) ^ n ∧
          |q.1.1.2.2.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.2.2| ≤ (2 : ℝ) ^ n ∧
          |q.2| ≤ (2 : ℝ) ^ n} := fun r =>
    ⟨(⟨(-(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 3,
          -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 0,
          -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 4,
          -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 1), by
        change -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 3 ≤ -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 4
        nlinarith [h34 r]⟩,
      -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 2),
      habs _ (hI r 3), habs _ (hI r 0), habs _ (hI r 4), habs _ (hI r 1), habs _ (hI r 2)⟩
  let G : ↥{q : ↥timeOrderedQuadruples × ℝ |
          |q.1.1.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.1| ≤ (2 : ℝ) ^ n ∧
          |q.1.1.2.2.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.2.2| ≤ (2 : ℝ) ^ n ∧
          |q.2| ≤ (2 : ℝ) ^ n} → ↥(kolmogorovChentsovIndexSet 3 0) := fun q =>
    ⟨![(q.1.1.1.2.1 + 2 ^ n) / (2 * 2 ^ n), (q.1.1.1.2.2.2 + 2 ^ n) / (2 * 2 ^ n),
        (q.1.2 + 2 ^ n) / (2 * 2 ^ n), (q.1.1.1.1 + 2 ^ n) / (2 * 2 ^ n),
        (q.1.1.1.2.2.1 + 2 ^ n) / (2 * 2 ^ n)], by
      have hst : q.1.1.1.1 ≤ q.1.1.1.2.2.1 := q.1.1.2
      refine ⟨fun i => ?_, (hunit _ q.2.1).1, by rw [add_zero], ?_, (hunit _ q.2.2.2.1).2⟩
      · fin_cases i
        · exact hunit _ q.2.2.1
        · exact hunit _ q.2.2.2.2.1
        · exact hunit _ q.2.2.2.2.2
      · change (q.1.1.1.1 + 2 ^ n) / (2 * 2 ^ n) + 0 ≤ (q.1.1.1.2.2.1 + 2 ^ n) / (2 * 2 ^ n)
        rw [add_zero, div_le_div_iff_of_pos_right (by positivity)]
        linarith⟩
  have haff : ∀ i : Fin (3 + 2), Continuous fun r : ↥(kolmogorovChentsovIndexSet 3 0) =>
      -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 i :=
    fun i => continuous_const.add
      (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
  have hFc : Continuous F :=
    Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
      ((haff 3).prodMk ((haff 0).prodMk ((haff 4).prodMk (haff 1)))) _) (haff 2)) _
  have hGc : Continuous G := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> fun_prop
  have hlr : ∀ r, G (F r) = r := by
    intro r
    apply Subtype.ext
    funext i
    fin_cases i <;> simp only [G, F, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> field_simp <;> ring
  have hrl : ∀ q, F (G q) = q := by
    intro q
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) ?_
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only [G, F, Fin.isValue, Matrix.cons_val] <;> field_simp <;> ring
    · simp only [G, F, Fin.isValue, Matrix.cons_val]
      field_simp
      ring
  let e : ↥(kolmogorovChentsovIndexSet 3 0) ≃ₜ
      ↥{q : ↥timeOrderedQuadruples × ℝ |
          |q.1.1.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.1| ≤ (2 : ℝ) ^ n ∧
          |q.1.1.2.2.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.2.2| ≤ (2 : ℝ) ^ n ∧
          |q.2| ≤ (2 : ℝ) ^ n} :=
    { toFun := F, invFun := G, left_inv := hlr, right_inv := hrl,
      continuous_toFun := hFc, continuous_invFun := hGc }
  refine ⟨e, fun r => ⟨rfl, rfl⟩, fun r => ?_⟩
  change ![-(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 3, -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 0,
      -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 4, -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 1,
      -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 2] ∈ dyadicPoints 5 ↔ r.1 ∈ kolmogorovChentsovDyadicSet 3 0
  rw [mem_dyadic_five_iff, mem_kcDyadicSet_three_iff r.2]
  constructor
  · intro h i
    fin_cases i
    · exact (isDyadic_affine_iff n (r.1 0)).1 (h 1)
    · exact (isDyadic_affine_iff n (r.1 1)).1 (h 3)
    · exact (isDyadic_affine_iff n (r.1 2)).1 (h 4)
    · exact (isDyadic_affine_iff n (r.1 3)).1 (h 0)
    · exact (isDyadic_affine_iff n (r.1 4)).1 (h 2)
  · intro h i
    fin_cases i
    · exact (isDyadic_affine_iff n (r.1 3)).2 (h 3)
    · exact (isDyadic_affine_iff n (r.1 0)).2 (h 0)
    · exact (isDyadic_affine_iff n (r.1 4)).2 (h 4)
    · exact (isDyadic_affine_iff n (r.1 1)).2 (h 1)
    · exact (isDyadic_affine_iff n (r.1 2)).2 (h 2)

end GreensCDRP

end
