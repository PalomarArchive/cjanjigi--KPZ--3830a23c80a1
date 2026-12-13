module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Run 071 item mom_MG: interval geometry

Calibration: a complete proof of the interface, with no message at the same module path.

Origin: Run 071 (drafting), audited in Run 074 (intake audit IMb)
-/

public section

namespace GreensCDRP

/-- Every common core has duration at most either original duration. -/
theorem common_core_duration_le (s₁ s₂ t₁ t₂ : ℝ) :
    min t₁ t₂ - max s₁ s₂ ≤ t₁ - s₁ ∧
      min t₁ t₂ - max s₁ s₂ ≤ t₂ - s₂ := by
  constructor
  · linarith [min_le_left t₁ t₂, le_max_left s₁ s₂]
  · linarith [min_le_right t₁ t₂, le_max_right s₁ s₂]

/-- In the disjoint case the original durations are controlled by time-coordinate changes. -/
theorem disjoint_interval_duration_control (s₁ s₂ t₁ t₂ : ℝ) (h : t₁ ≤ s₂) :
    t₁ - s₁ ≤ |s₁ - s₂| ∧ t₂ - s₂ ≤ |t₁ - t₂| := by
  constructor
  · linarith [neg_le_abs (s₁ - s₂)]
  · linarith [neg_le_abs (t₁ - t₂)]

/-- Close initial times preserve half the original positive gap in the common core. -/
theorem common_core_gap_of_close_starts (s₁ s₂ t₁ t₂ δ : ℝ)
    (h₁ : δ < t₁ - s₁) (h₂ : δ < t₂ - s₂) (hs : |s₁ - s₂| < δ / 2) :
    δ / 2 < min t₁ t₂ - max s₁ s₂ := by
  rcases le_total t₁ t₂ with ht | ht <;>
    rcases le_total s₁ s₂ with hs' | hs'
  · rw [min_eq_left ht, max_eq_right hs']
    linarith [neg_le_abs (s₁ - s₂)]
  · rw [min_eq_left ht, max_eq_left hs']
    have hn := abs_nonneg (s₁ - s₂)
    linarith
  · rw [min_eq_right ht, max_eq_right hs']
    have hn := abs_nonneg (s₁ - s₂)
    linarith
  · rw [min_eq_right ht, max_eq_left hs']
    linarith [le_abs_self (s₁ - s₂)]

end GreensCDRP

end
