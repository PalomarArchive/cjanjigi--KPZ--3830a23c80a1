module

public import GreensCDRP.Continuity.KCRoundBasic
public import Mathlib.Topology.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# KC-06b: nesting, eventual identity, convergence and density of dyadic rounding

Interface of helper item KC-06b.
-/

public section

namespace GreensCDRP

open Filter
open scoped Topology

private theorem ceil_ceil_div (a : ℝ) (N : ℕ) (hN : 0 < N) :
    ⌈(⌈a⌉₊ : ℝ) / N⌉₊ = ⌈a / N⌉₊ := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hp).mpr
    have h : ⌈a⌉₊ ≤ ⌈a / N⌉₊ * N := by
      apply Nat.ceil_le.mpr
      simp only [Nat.cast_mul]
      exact (div_le_iff₀ hp).mp (Nat.le_ceil (a / N))
    exact_mod_cast h
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hp).mpr
    exact (Nat.le_ceil a).trans ((div_le_iff₀ hp).mp (Nat.le_ceil ((⌈a⌉₊ : ℝ) / N)))

private theorem floor_floor_div (a : ℝ) (N : ℕ) :
    ⌊(⌊a⌋₊ : ℝ) / N⌋₊ = ⌊a / N⌋₊ := by
  rw [Nat.floor_div_eq_div, Nat.floor_div_natCast]

/-- R3: rounding to a coarser level after a finer one equals rounding to the coarser level. -/
theorem kcRound_kcRound {m : ℕ} {l l' : Fin (m + 2) → ℕ} (hll' : ∀ i, l i ≤ l' i)
    {x : Fin (m + 2) → ℝ} : kcRound m l (kcRound m l' x) = kcRound m l x := by
  funext i
  have hp : (2 : ℝ) ^ l' i = 2 ^ l i * 2 ^ (l' i - l i) := by
    rw [← pow_add, Nat.add_sub_of_le (hll' i)]
  have hr (a : ℝ) : a / 2 ^ l' i * 2 ^ l i = a / (2 ^ (l' i - l i) : ℕ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [hp]
    field_simp
  have hx : x i * 2 ^ l' i / (2 ^ (l' i - l i) : ℕ) = x i * 2 ^ l i := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [hp]
    field_simp
  simp only [kcRound, kcPt, kcRoundIdx]
  split_ifs <;> rw [hr]
  · rw [ceil_ceil_div _ _ (by positivity), hx]
  · rw [floor_floor_div, hx]

/-- R5: a dyadic point is fixed by rounding at all late stages. -/
theorem kcRound_eventually_eq {m : ℕ} {δ : ℝ} {L : ℕ → Fin (m + 2) → ℕ}
    (hL : ∀ n i, n ≤ L n i) {x : Fin (m + 2) → ℝ} (hx : x ∈ kolmogorovChentsovDyadicSet m δ) :
    ∃ N, ∀ n ≥ N, kcRound m (L n) x = x := by
  obtain ⟨N, _, k, hk⟩ := exists_level_ge_of_mem_kcDyadicSet hx 0
  refine ⟨N, fun n hn => ?_⟩
  have hl : ∀ i, N ≤ L n i := fun i => hn.trans (hL n i)
  have heq : x = kcPt m (L n) (fun i => k i * 2 ^ (L n i - N)) := by
    rw [hk]
    funext i
    have hp : (2 : ℝ) ^ L n i = 2 ^ N * 2 ^ (L n i - N) := by
      rw [← pow_add, Nat.add_sub_of_le (hl i)]
    simp only [kcPt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hp]
    field_simp
  rw [heq, kcRound_kcPt]

/-- R7. -/
theorem tendsto_kcRound {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Tendsto (fun n : ℕ => kcRound m (fun _ => n) x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _))
    (Eventually.of_forall (fun n => (abs_kcRound_sub_lt (fun _ => n) hx i).le))
  simpa only [one_div, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1))

/-- R8: the dyadic points are dense in the index set. -/
theorem dense_kcDyadicSet (m : ℕ) (δ : ℝ) :
    Dense {x : ↥(kolmogorovChentsovIndexSet m δ) | x.1 ∈ kolmogorovChentsovDyadicSet m δ} := by
  intro x
  let u : ℕ → ↥(kolmogorovChentsovIndexSet m δ) := fun n =>
    ⟨kcRound m (fun _ => n) x.1, kcRound_mem_kcIndexSet _ x.2⟩
  apply mem_closure_of_tendsto (f := u) (b := atTop) ?_ (Eventually.of_forall ?_)
  · apply tendsto_subtype_rng.mpr
    exact tendsto_kcRound (fun i => (mem_Icc_of_mem_kcIndexSet x.2 i).1)
  · intro n
    exact kcRound_mem_kcDyadicSet _ x.2

/-- Dyadic approximants of a point of the index set, within `2⁻ⁿ` in every coordinate. -/
theorem exists_seq_kcDyadicSet_tendsto {m : ℕ} {δ : ℝ} (s : ↥(kolmogorovChentsovIndexSet m δ)) :
    ∃ u : ℕ → ↥(kolmogorovChentsovIndexSet m δ), (∀ n, (u n).1 ∈ kolmogorovChentsovDyadicSet m δ) ∧
      (∀ n i, |(u n).1 i - s.1 i| < 1 / 2 ^ n) ∧ Tendsto u atTop (𝓝 s) := by
  refine ⟨fun n => ⟨kcRound m (fun _ => n) s.1, kcRound_mem_kcIndexSet _ s.2⟩,
    fun n => kcRound_mem_kcDyadicSet _ s.2, ?_, ?_⟩
  · intro n i
    exact abs_kcRound_sub_lt _ (fun j => (mem_Icc_of_mem_kcIndexSet s.2 j).1) i
  · apply tendsto_subtype_rng.mpr
    exact tendsto_kcRound (fun i => (mem_Icc_of_mem_kcIndexSet s.2 i).1)

end GreensCDRP

end
