module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic

/-! Shared ordered observation grids for `eq:Q2pt` and `prop:polyexist(iii)`. -/

@[expose] public section

namespace GreensCDRP

open Set

/-- The finite observation times in `prop:polyexist(iii)` can be sorted on one
grid, with both ambient endpoints adjoined. -/
theorem exists_sorted_path_grid (s t : ℝ) (h : s < t)
    (S : Finset ↥(Icc s t)) :
    ∃ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)), StrictMono τ ∧
      τ 0 = ⟨s, le_rfl, h.le⟩ ∧
      τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ ∧
      ∀ r ∈ S, ∃ i, τ i = r := by
  classical
  let a : ↥(Icc s t) := ⟨s, le_rfl, h.le⟩
  let b : ↥(Icc s t) := ⟨t, h.le, le_rfl⟩
  let T := insert a (insert b S)
  have ha : a ∈ T := Finset.mem_insert_self _ _
  have hb : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hab : a ≠ b := fun hab => h.ne (congrArg Subtype.val hab)
  have hcard : 2 ≤ T.card := by
    have := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
    omega
  let k := T.card - 2
  have hk : T.card = k + 2 := by dsimp [k]; omega
  let e := T.orderIsoOfFin hk
  let τ : Fin (k + 2) → ↥(Icc s t) := fun i => (e i).1
  have hτ : StrictMono τ := (Subtype.strictMono_coe _).comp e.strictMono
  have he (r : ↥T) : τ (e.symm r) = r.1 :=
    congrArg Subtype.val (e.apply_symm_apply r)
  -- The interval endpoints are the least and greatest entries of the sorted grid.
  have hleft : τ 0 = a := by
    apply Subtype.ext
    have hle : τ 0 ≤ a := (hτ.monotone (Fin.zero_le (e.symm ⟨a, ha⟩))).trans_eq
      (he ⟨a, ha⟩)
    exact le_antisymm hle (τ 0).2.1
  have hright : τ (Fin.last (k + 1)) = b := by
    apply Subtype.ext
    have hle : b ≤ τ (Fin.last (k + 1)) :=
      (he ⟨b, hb⟩).symm.trans_le (hτ.monotone (Fin.le_last _))
    exact le_antisymm (τ (Fin.last (k + 1))).2.2 hle
  refine ⟨k, τ, hτ, hleft, hright, ?_⟩
  intro r hr
  have hrT : r ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)
  exact ⟨e.symm ⟨r, hrT⟩, he ⟨r, hrT⟩⟩

/-- For the two-time estimate in `lem:Qbridge`, insert the two observation times
into an increasing grid with both endpoints. -/
theorem exists_grid_containing_pair {s t : ℝ} (h : s < t)
    (u v : ↥(Icc s t)) (huv : u < v) :
    ∃ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)), StrictMono τ ∧
      τ 0 = ⟨s, le_rfl, h.le⟩ ∧ τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ ∧
      ∃ i j, i < j ∧ τ i = u ∧ τ j = v := by
  classical
  -- Sort the observation set together with the ambient endpoints.
  obtain ⟨k, τ, hτ, hleft, hright, hcover⟩ :=
    exists_sorted_path_grid s t h ({u, v} : Finset ↥(Icc s t))
  obtain ⟨i, hi⟩ := hcover u (Finset.mem_insert_self _ _)
  obtain ⟨j, hj⟩ := hcover v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- Strict ordering transfers the observation order to its grid indices.
  refine ⟨k, τ, hτ, hleft, hright, i, j, ?_, hi, hj⟩
  exact hτ.lt_iff_lt.mp (by simpa only [hi, hj] using huv)

end GreensCDRP

end
