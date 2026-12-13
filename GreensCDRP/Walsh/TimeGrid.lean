module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic

/-!
# W12a: a common time grid for finitely many intervals

Interface of helper item W12a (Run 035 plan, revision 2.1, §4.2). Finitely many intervals
`(a_i, b_i]` with endpoints `≥ s` have a common grid `s = τ_0 < τ_1 < ⋯ < τ_N` containing every
endpoint. The grid cells `(τ_j, τ_{j+1}]` are pairwise disjoint, and the indicator of each
`(a_i, b_i]` is the sum of the indicators of the cells it contains.
-/

public section

namespace GreensCDRP

/-- W12a. A strictly increasing grid `τ : Fin (N + 1) → ℝ` starting at `s` and containing every
endpoint, with `1_{(a_i, b_i]} = ∑_{j : a_i ≤ τ_j, τ_{j+1} ≤ b_i} 1_{(τ_j, τ_{j+1}]}`. -/
theorem exists_grid_indicator_Ioc_eq_sum (s : ℝ) (n : ℕ) (a b : Fin n → ℝ)
    (ha : ∀ i, s ≤ a i) (hb : ∀ i, s ≤ b i) :
    ∃ (N : ℕ) (τ : Fin (N + 1) → ℝ), StrictMono τ ∧ τ 0 = s ∧
      (∀ i, a i ∈ Set.range τ) ∧ (∀ i, b i ∈ Set.range τ) ∧
      Pairwise (Function.onFun Disjoint fun j : Fin N => Set.Ioc (τ j.castSucc) (τ j.succ)) ∧
      ∀ (i : Fin n) (r : ℝ), (Set.Ioc (a i) (b i)).indicator (fun _ => (1 : ℝ)) r =
        ∑ j : Fin N, if a i ≤ τ j.castSucc ∧ τ j.succ ≤ b i then
          (Set.Ioc (τ j.castSucc) (τ j.succ)).indicator (fun _ => (1 : ℝ)) r else 0 := by
  classical
  let E : Finset ℝ := insert s (Finset.univ.image a ∪ Finset.univ.image b)
  have hs : s ∈ E := by simp [E]
  have hpos : 0 < E.card := Finset.card_pos.mpr ⟨s, hs⟩
  obtain ⟨N, hcard⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  let τ : Fin (N + 1) → ℝ := E.orderEmbOfFin hcard
  have hτ : StrictMono τ := (E.orderEmbOfFin hcard).strictMono
  have hrange : Set.range τ = (E : Set ℝ) := Finset.range_orderEmbOfFin E hcard
  have hleast : ∀ x ∈ E, s ≤ x := by
    intro x hx
    simp only [E, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact le_rfl
    · exact ha i
    · exact hb i
  have hzero : τ 0 = s := by
    apply le_antisymm
    · obtain ⟨l, hl⟩ : s ∈ Set.range τ := by
        rw [hrange]
        exact hs
      exact hl ▸ hτ.monotone (Fin.zero_le l)
    · exact hleast _ (Finset.orderEmbOfFin_mem E hcard 0)
  have harange : ∀ i, a i ∈ Set.range τ := by
    intro i
    rw [hrange]
    simp [E]
  have hbrange : ∀ i, b i ∈ Set.range τ := by
    intro i
    rw [hrange]
    simp [E]
  have hdis : Pairwise (Function.onFun Disjoint fun j : Fin N =>
      Set.Ioc (τ j.castSucc) (τ j.succ)) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro r hrj hrk
    rcases lt_or_gt_of_ne hjk with h | h
    · have hle : j.succ ≤ k.castSucc := by change j.val + 1 ≤ k.val; omega
      exact (not_lt_of_ge (le_trans hrj.2 (hτ.monotone hle))) hrk.1
    · have hle : k.succ ≤ j.castSucc := by change k.val + 1 ≤ j.val; omega
      exact (not_lt_of_ge (le_trans hrk.2 (hτ.monotone hle))) hrj.1
  refine ⟨N, τ, hτ, hzero, harange, hbrange, hdis, ?_⟩
  intro i r
  have hcell : ∀ j : Fin N, a i ≤ τ j.castSucc ∧ τ j.succ ≤ b i →
      r ∈ Set.Ioc (τ j.castSucc) (τ j.succ) → r ∈ Set.Ioc (a i) (b i) := by
    intro j hj hr
    exact ⟨lt_of_le_of_lt hj.1 hr.1, le_trans hr.2 hj.2⟩
  by_cases hr : r ∈ Set.Ioc (a i) (b i)
  · obtain ⟨α, hα⟩ := harange i
    obtain ⟨β, hβ⟩ := hbrange i
    let S : Finset (Fin (N + 1)) := Finset.univ.filter (fun k => r ≤ τ k)
    have hβS : β ∈ S := by simp [S, hβ, hr.2]
    have hSne : S.Nonempty := ⟨β, hβS⟩
    let k := S.min' hSne
    have hk : r ≤ τ k := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hkβ : k ≤ β := Finset.min'_le S β hβS
    have hαk : α < k := (hτ.lt_iff_lt).mp (lt_of_lt_of_le (hα ▸ hr.1) hk)
    have hkpos : 0 < k.val := by change α.val < k.val at hαk; omega
    let j : Fin N := ⟨k.val - 1, by have := k.isLt; omega⟩
    have hjs : j.succ = k := by apply Fin.ext; dsimp [j]; omega
    have hjlt : j.castSucc < k := by rw [← hjs]; exact Fin.castSucc_lt_succ
    have hjr : τ j.castSucc < r := by
      by_contra h
      have hjS : j.castSucc ∈ S := by simp [S, le_of_not_gt h]
      exact (not_lt_of_ge (Finset.min'_le S j.castSucc hjS)) hjlt
    have hαj : α ≤ j.castSucc := by change α.val ≤ j.val; dsimp [j]; change α.val < k.val at hαk; omega
    have hjcond : a i ≤ τ j.castSucc ∧ τ j.succ ≤ b i :=
      ⟨hα ▸ hτ.monotone hαj, by rw [hjs]; exact hβ ▸ hτ.monotone hkβ⟩
    have hjmem : r ∈ Set.Ioc (τ j.castSucc) (τ j.succ) := ⟨hjr, hjs ▸ hk⟩
    rw [Set.indicator_of_mem hr]
    symm
    rw [Finset.sum_eq_single j]
    · split_ifs
      exact Set.indicator_of_mem hjmem _
    · intro l _ hlj
      split_ifs with hl
      · apply Set.indicator_of_notMem
        intro hlmem
        exact (Set.disjoint_left.mp (hdis hlj) hlmem hjmem)
      · rfl
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  · rw [Set.indicator_of_notMem hr]
    symm
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hj
    · apply Set.indicator_of_notMem
      exact fun hjmem => hr (hcell j hj hjmem)
    · rfl

end GreensCDRP

end
