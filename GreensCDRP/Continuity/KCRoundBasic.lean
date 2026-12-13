module

public import GreensCDRP.Continuity.KCSets
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-!
# KC-06a: dyadic rounding, membership and one-step bounds

Interface of helper item KC-06a.
-/

public section

namespace GreensCDRP

private theorem floor_bounds (z : ℝ) (n : ℕ) (hz : 0 ≤ z) :
    0 ≤ (⌊z * 2 ^ n⌋₊ : ℝ) / 2 ^ n ∧
    (⌊z * 2 ^ n⌋₊ : ℝ) / 2 ^ n ≤ z ∧
    z < (⌊z * 2 ^ n⌋₊ : ℝ) / 2 ^ n + 1 / 2 ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hf := Nat.floor_le (mul_nonneg hz hp.le)
  have ht := Nat.lt_floor_add_one (z * 2 ^ n)
  refine ⟨by positivity, (div_le_iff₀ hp).2 hf, ?_⟩
  apply (lt_div_iff₀ hp).2 at ht
  simpa only [add_div, one_div] using ht

private theorem ceil_bounds (z : ℝ) (n : ℕ) (hz : 0 ≤ z) :
    z ≤ (⌈z * 2 ^ n⌉₊ : ℝ) / 2 ^ n ∧
    (⌈z * 2 ^ n⌉₊ : ℝ) / 2 ^ n < z + 1 / 2 ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hc := Nat.le_ceil (z * 2 ^ n)
  have ht := Nat.ceil_lt_add_one (mul_nonneg hz hp.le)
  refine ⟨(le_div_iff₀ hp).2 hc, ?_⟩
  apply (div_lt_iff₀ hp).2
  rw [add_mul, div_mul_cancel₀ 1 hp.ne']
  exact ht

private theorem round_le_one {m : ℕ} (l : Fin (m + 2) → ℕ)
    {x : Fin (m + 2) → ℝ} {i : Fin (m + 2)} (hi : x i ≤ 1) :
    kcRound m l x i ≤ 1 := by
  have hp : (0 : ℝ) < 2 ^ l i := by positivity
  have hz : x i * 2 ^ l i ≤ (2 ^ l i : ℕ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    nlinarith
  unfold kcRound kcPt kcRoundIdx
  split_ifs
  · apply (div_le_one hp).2
    exact_mod_cast (Nat.ceil_le.mpr hz)
  · apply (div_le_one hp).2
    exact_mod_cast (Nat.floor_le_of_le hz)


/-- R1: rounding keeps a point of `kolmogorovChentsovIndexSet` in `kolmogorovChentsovIndexSet` (floor below, ceiling in the last
coordinate). -/
theorem kcRound_mem_kcIndexSet {m : ℕ} {δ : ℝ} (l : Fin (m + 2) → ℕ) {x : Fin (m + 2) → ℝ}
    (hx : x ∈ kolmogorovChentsovIndexSet m δ) : kcRound m l x ∈ kolmogorovChentsovIndexSet m δ := by
  have hnonneg := fun i => (mem_Icc_of_mem_kcIndexSet hx i).1
  have hupper := fun i => round_le_one l (mem_Icc_of_mem_kcIndexSet hx i).2
  have hpen := floor_bounds (x (Fin.castSucc (Fin.last m))) (l (Fin.castSucc (Fin.last m))) (hnonneg (Fin.castSucc (Fin.last m)))
  have hlast := ceil_bounds (x (Fin.last (m + 1))) (l (Fin.last (m + 1))) (hnonneg (Fin.last (m + 1)))
  simp only [kolmogorovChentsovIndexSet, Set.mem_ofPred_eq] at hx ⊢
  have hpeneq : kcRound m l x (Fin.castSucc (Fin.last m)) =
      (⌊x (Fin.castSucc (Fin.last m)) * 2 ^ l (Fin.castSucc (Fin.last m))⌋₊ : ℝ) /
        2 ^ l (Fin.castSucc (Fin.last m)) := by
    simp only [kcRound, kcPt, kcRoundIdx, castSucc_last_ne_last, ite_false]
  have hlasteq : kcRound m l x (Fin.last (m + 1)) =
      (⌈x (Fin.last (m + 1)) * 2 ^ l (Fin.last (m + 1))⌉₊ : ℝ) /
        2 ^ l (Fin.last (m + 1)) := by simp only [kcRound, kcPt, kcRoundIdx, ite_true]
  refine ⟨fun j => ⟨?_, hupper _⟩, ?_, ?_, ?_, hupper _⟩
  · dsimp [kcRound, kcPt]
    positivity
  · rw [hpeneq]; exact hpen.1
  · linarith [hx.2.2.1]
  · rw [hpeneq, hlasteq]
    linarith [hpen.2.1, hlast.1, hx.2.2.2.1]

theorem kcRoundIdx_mem_kcBox {m : ℕ} {δ : ℝ} (l : Fin (m + 2) → ℕ) {x : Fin (m + 2) → ℝ}
    (hx : x ∈ kolmogorovChentsovIndexSet m δ) : kcRoundIdx m l x ∈ kcBox m l := by
  exact mem_kcBox_of_kcPt_mem (kcRound_mem_kcIndexSet l hx)

theorem kcRound_mem_kcDyadicSet {m : ℕ} {δ : ℝ} (l : Fin (m + 2) → ℕ) {x : Fin (m + 2) → ℝ}
    (hx : x ∈ kolmogorovChentsovIndexSet m δ) : kcRound m l x ∈ kolmogorovChentsovDyadicSet m δ := by
  exact kcPt_mem_kcDyadicSet (kcRound_mem_kcIndexSet l hx)

/-- R2: the rounding error is below one grid step. -/
theorem abs_kcRound_sub_lt {m : ℕ} (l : Fin (m + 2) → ℕ) {x : Fin (m + 2) → ℝ}
    (hx : ∀ i, 0 ≤ x i) (i : Fin (m + 2)) : |kcRound m l x i - x i| < 1 / 2 ^ l i := by
  have hf := floor_bounds (x i) (l i) (hx i)
  have hc := ceil_bounds (x i) (l i) (hx i)
  have hp : (0 : ℝ) < 1 / 2 ^ l i := by positivity
  unfold kcRound kcPt kcRoundIdx
  split_ifs <;> rw [abs_lt] <;> constructor <;> linarith

/-- R4: grid points round to themselves. -/
theorem kcRoundIdx_kcPt (m : ℕ) (l k : Fin (m + 2) → ℕ) : kcRoundIdx m l (kcPt m l k) = k :=
  by
  funext i
  have hp : (2 : ℝ) ^ l i ≠ 0 := by positivity
  simp only [kcRoundIdx, kcPt, div_mul_cancel₀ _ hp]
  split_ifs <;> simp only [Nat.ceil_natCast, Nat.floor_natCast]

theorem kcRound_kcPt (m : ℕ) (l k : Fin (m + 2) → ℕ) : kcRound m l (kcPt m l k) = kcPt m l k :=
  by
  unfold kcRound
  rw [kcRoundIdx_kcPt]

/-- R6: points within one grid step round to indices at most one step apart. -/
theorem natDist_kcRoundIdx_le_one {m : ℕ} (l : Fin (m + 2) → ℕ) {x y : Fin (m + 2) → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, |x i - y i| ≤ 1 / 2 ^ l i)
    (i : Fin (m + 2)) : Nat.dist (kcRoundIdx m l x i) (kcRoundIdx m l y i) ≤ 1 := by
  have hp : (0 : ℝ) < 2 ^ l i := by positivity
  have hab := (abs_le.mp (hxy i))
  have hd : x i * 2 ^ l i ≤ y i * 2 ^ l i + 1 ∧
      y i * 2 ^ l i ≤ x i * 2 ^ l i + 1 := by
    have h1 := mul_le_mul_of_nonneg_right hab.1 hp.le
    have h2 := mul_le_mul_of_nonneg_right hab.2 hp.le
    rw [neg_mul, div_mul_cancel₀ 1 hp.ne'] at h1
    rw [div_mul_cancel₀ 1 hp.ne'] at h2
    constructor <;> nlinarith
  have hx0 := mul_nonneg (hx i) hp.le
  have hy0 := mul_nonneg (hy i) hp.le
  unfold kcRoundIdx
  split_ifs
  · have hxc := Nat.le_ceil (x i * 2 ^ l i)
    have hyc := Nat.le_ceil (y i * 2 ^ l i)
    have hxt := Nat.ceil_lt_add_one hx0
    have hyt := Nat.ceil_lt_add_one hy0
    have h1 : ⌈x i * 2 ^ l i⌉₊ < ⌈y i * 2 ^ l i⌉₊ + 2 := by exact_mod_cast (show (⌈x i * 2 ^ l i⌉₊ : ℝ) < ⌈y i * 2 ^ l i⌉₊ + 2 by linarith)
    have h2 : ⌈y i * 2 ^ l i⌉₊ < ⌈x i * 2 ^ l i⌉₊ + 2 := by exact_mod_cast (show (⌈y i * 2 ^ l i⌉₊ : ℝ) < ⌈x i * 2 ^ l i⌉₊ + 2 by linarith)
    unfold Nat.dist
    omega
  · have hxf := Nat.floor_le hx0
    have hyf := Nat.floor_le hy0
    have hxt := Nat.lt_floor_add_one (x i * 2 ^ l i)
    have hyt := Nat.lt_floor_add_one (y i * 2 ^ l i)
    have h1 : ⌊x i * 2 ^ l i⌋₊ < ⌊y i * 2 ^ l i⌋₊ + 2 := by exact_mod_cast (show (⌊x i * 2 ^ l i⌋₊ : ℝ) < ⌊y i * 2 ^ l i⌋₊ + 2 by linarith)
    have h2 : ⌊y i * 2 ^ l i⌋₊ < ⌊x i * 2 ^ l i⌋₊ + 2 := by exact_mod_cast (show (⌊y i * 2 ^ l i⌋₊ : ℝ) < ⌊x i * 2 ^ l i⌋₊ + 2 by linarith)
    unfold Nat.dist
    omega

end GreensCDRP

end
