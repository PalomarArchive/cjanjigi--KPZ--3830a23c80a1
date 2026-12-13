module

public import GreensCDRP.Polymer.GridCoordinates

/-! Evaluation on an interval grid with both endpoint pins. -/

@[expose] public section

namespace GreensCDRP

open Set

/-- On paths with the given endpoints, adjoining the pins to the interior
evaluations recovers the entire grid for the centering identity in `lem:BBest`. -/
theorem pinnedCoordinates_eval {k : ℕ} {s t : ℝ} (h : s < t)
    (τ : Fin (k + 2) → Icc s t) (h0 : (τ 0).1 = s)
    (hlast : (τ (Fin.last (k + 1))).1 = t) (y x : ℝ) (w : C(Icc s t, ℝ))
    (hy : w ⟨s, le_rfl, h.le⟩ = y) (hx : w ⟨t, h.le, le_rfl⟩ = x)
    (i : Fin (k + 2)) :
    pinnedCoordinates y x (fun j => w (τ j.succ.castSucc)) i = w (τ i) := by
  have hs : τ 0 = ⟨s, le_rfl, h.le⟩ := Subtype.ext h0
  have ht : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ := Subtype.ext hlast
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [pinnedCoordinates_zero, hs, hy]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.succ_last, pinnedCoordinates_last, ht, hx]
    · rw [← Fin.castSucc_succ, pinnedCoordinates_interior]

end GreensCDRP

end
