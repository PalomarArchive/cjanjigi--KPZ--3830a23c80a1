module

public import GreensCDRP.Polymer.PathLaw
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

@[expose] public section
namespace GreensCDRP
open MeasureTheory Set Filter Topology

/-- Adjoining the endpoints and sorting gives the padded grids used in
`prop:conv:weak`, including when the requested finite set is empty. -/
theorem exists_padded_grid {s t : ℝ} (h : s < t) (A : Finset (Icc s t)) :
    ∃ (k : ℕ) (τ : Fin (k + 2) → Icc s t), StrictMono τ ∧
      τ 0 = ⟨s, le_rfl, h.le⟩ ∧
      τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ ∧
      ∀ u : A, ∃ i, τ i = u := by
  classical
  let l : Icc s t := ⟨s, le_rfl, h.le⟩
  let r : Icc s t := ⟨t, h.le, le_rfl⟩
  let F := insert l (insert r A)
  have hl : l ∈ F := Finset.mem_insert_self _ _
  have hr : r ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hne : l ≠ r := fun he => h.ne (congrArg Subtype.val he)
  have hc : 2 ≤ F.card := (show F.Nontrivial from ⟨l, hl, r, hr, hne⟩).two_le_card
  let k := F.card - 2
  have hcard : F.card = k + 2 := by dsimp only [k]; omega
  let e := F.orderIsoOfFin hcard
  let τ : Fin (k + 2) → Icc s t := fun i => (e i).val
  have hτ : StrictMono τ := (Subtype.strictMono_coe _).comp e.strictMono
  have hleft : τ 0 = l := by
    obtain ⟨i, hi⟩ := e.surjective ⟨l, hl⟩
    apply le_antisymm
    · have hv : τ i = l := congrArg Subtype.val hi
      rw [← hv]
      exact hτ.monotone (Fin.zero_le i)
    · exact (τ 0).property.1
  have hright : τ (Fin.last (k + 1)) = r := by
    obtain ⟨i, hi⟩ := e.surjective ⟨r, hr⟩
    apply le_antisymm
    · exact (τ (Fin.last (k + 1))).property.2
    · have hv : τ i = r := congrArg Subtype.val hi
      rw [← hv]
      exact hτ.monotone (Fin.le_last i)
  refine ⟨k, τ, hτ, hleft, hright, ?_⟩
  intro u
  obtain ⟨i, hi⟩ := e.surjective
    ⟨u.val, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.property)⟩
  exact ⟨i, congrArg Subtype.val hi⟩

end GreensCDRP
