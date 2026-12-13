module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Fin.Tuple.Basic

/-! Endpoint coordinates for the finite grids in `eq:p2pdef`. -/

@[expose] public section

namespace GreensCDRP

/-- The full spatial tuple in `eq:p2pdef`: interior coordinates with the two pins. -/
def pinnedCoordinates {k : ℕ} (y x : ℝ) (w : Fin k → ℝ) : Fin (k + 2) → ℝ :=
  Fin.cons y (Fin.snoc w x)

/-- The first coordinate in `eq:p2pdef` is the initial pin. -/
@[simp] theorem pinnedCoordinates_zero {k : ℕ} (y x : ℝ) (w : Fin k → ℝ) :
    pinnedCoordinates y x w 0 = y := rfl

/-- The last coordinate in `eq:p2pdef` is the terminal pin. -/
@[simp] theorem pinnedCoordinates_last {k : ℕ} (y x : ℝ) (w : Fin k → ℝ) :
    pinnedCoordinates y x w (Fin.last (k + 1)) = x := by
  exact Fin.snoc_last (α := fun _ => ℝ) x w

/-- The strictly interior coordinates in `eq:p2pdef` are unchanged by padding. -/
@[simp] theorem pinnedCoordinates_interior {k : ℕ} (y x : ℝ) (w : Fin k → ℝ)
    (i : Fin k) : pinnedCoordinates y x w i.succ.castSucc = w i := by
  exact Fin.snoc_castSucc (α := fun _ => ℝ) x w i

/-- Adjoining the endpoint coordinates in `eq:p2pdef` is continuous. -/
theorem continuous_pinnedCoordinates {k : ℕ} (y x : ℝ) :
    Continuous (pinnedCoordinates (k := k) y x) :=
  continuous_const.finCons (continuous_id.finSnoc (A := fun _ => ℝ) continuous_const)

/-- Adjoining the endpoint coordinates in `eq:p2pdef` is measurable. -/
theorem measurable_pinnedCoordinates {k : ℕ} (y x : ℝ) :
    Measurable (pinnedCoordinates (k := k) y x) :=
  (continuous_pinnedCoordinates y x).measurable

/-- Adjoining the fixed endpoints is a measurable coordinate map in
`eq:p2pdef`. -/
theorem measurable_segment_pad {k : ℕ} (y x : ℝ) :
    Measurable (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)) := by
  exact measurable_pinnedCoordinates y x

end GreensCDRP

end
