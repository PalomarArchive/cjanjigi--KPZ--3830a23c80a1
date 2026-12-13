module

public import Mathlib.Tactic

/-! Deterministic free bridge chord estimates for CGH `p.locreg`, at every
width `0 < a ≤ 1`. The free bridge mean for corrected heights is the affine
chord minus the parabolic bridge correction. -/

@[expose] public section

namespace KPZErgodicity

/-- Full width first-hit chord estimate, in the corrected-height coordinates
used by CGH `p.locreg` (first-hit argument in KM-OUTLINE-INT, §2). -/
theorem cgh_full_width_first_hit_chord
    (a c s y : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hc : 0 ≤ c) (hca : c ≤ a)
    (hs : 32 ≤ s) :
    let r := s * Real.sqrt a
    let α := (a - c) / (2 - c)
    min (s / 4) (y + 3 * r / 8) + r / 32 ≤
      (1 - α) * (y + r) + α * (-s / 4) - (a - c) * (2 - a) / 2 := by
  dsimp
  set r : ℝ := s * Real.sqrt a
  set α : ℝ := (a - c) / (2 - c)
  -- Bound the square root and the interpolation weight.
  have hs0 : 0 ≤ s := by linarith
  have hroot0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hroot1 : Real.sqrt a ≤ 1 := by simpa using Real.sqrt_le_sqrt ha1
  have hroot_ge : a ≤ Real.sqrt a := by
    have hm := mul_le_mul_of_nonneg_left hroot1 (Real.sqrt_nonneg a)
    simpa only [mul_one, ← pow_two, Real.sq_sqrt ha.le] using hm
  have hr0 : 0 ≤ r := mul_nonneg hs0 hroot0
  have hden : 0 < 2 - c := by linarith
  have hα0 : 0 ≤ α := by dsimp [α]; exact div_nonneg (by linarith) hden.le
  have hα : α ≤ a / 2 := by
    dsimp [α]
    rw [div_le_iff₀ hden]
    have hm := mul_le_mul_of_nonneg_left ha1 hc
    nlinarith
  have hαhalf : α ≤ (1 : ℝ) / 2 := by linarith [hα, ha1]
  -- Bound the parabolic correction and the interpolation losses.
  have hcor : (a - c) * (2 - a) / 2 ≤ a := by
    have hleft : 0 ≤ a - c := by linarith
    have hprod := mul_le_mul_of_nonneg_left (show 2 - a ≤ 2 by linarith) hleft
    nlinarith [hc]
  have hαs : α * s / 2 ≤ r / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hα hs0
    have hmul2 := mul_le_mul_of_nonneg_left hroot_ge hs0
    dsimp [r]
    nlinarith
  have hαr : α * (5 * r / 8) ≤ 5 * r / 16 := by
    have hm := mul_le_mul_of_nonneg_right hαhalf (show 0 ≤ 5 * r / 8 by positivity)
    nlinarith
  have hbase : r / 16 - a ≥ r / 32 := by
    have h32 := mul_le_mul_of_nonneg_left hroot_ge (show (0 : ℝ) ≤ 32 by norm_num)
    have hs32 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg a)
    nlinarith
  -- At the crossover, both cutoff expressions agree and the gap has a margin.
  have hcross : (1 - α) * (s / 4 + 5 * r / 8) + α * (-s / 4) -
      (a - c) * (2 - a) / 2 - s / 4 ≥ r / 32 := by
    nlinarith [hαr, hαs, hcor, hbase]
  -- Moving away from the crossover only increases the gap in either case.
  rcases le_total y (s / 4 - 3 * r / 8) with hy | hy
  · have htarget : min (s / 4) (y + 3 * r / 8) = y + 3 * r / 8 := by
      rw [min_eq_right]; linarith
    rw [htarget]
    have hmono := mul_nonneg hα0 (sub_nonneg.mpr hy)
    nlinarith [hcross, hmono]
  · have htarget : min (s / 4) (y + 3 * r / 8) = s / 4 := by
      rw [min_eq_left]; linarith
    rw [htarget]
    have hmono := mul_nonneg (sub_nonneg.mpr (show 1 - α ≥ 0 by linarith))
      (sub_nonneg.mpr hy)
    nlinarith [hcross, hmono]

/-- Reverse interval corrected chord stays above the terminal height minus
the retained rise, for CGH `p.locreg` (KM-OUTLINE-INT, §2). -/
theorem cgh_full_width_reverse_chord
    (a u s z : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hu : 0 ≤ u) (hua : u ≤ a)
    (hs : 32 ≤ s) (hz : z ≤ s / 4) :
    z - 3 * s * Real.sqrt a / 8 + s * Real.sqrt a / 32 ≤
      ((a - u) / 2) * (-s / 4) + (1 - (a - u) / 2) * z -
        ((u - (a - 2)) * (a - u)) / 2 := by
  -- Bound the displacement and show that the scale absorbs its correction.
  have hv : 0 ≤ a - u := by linarith
  have hfrac : 0 ≤ (a - u) / 2 := by positivity
  have hs0 : 0 ≤ s := by linarith
  have hroot1 : Real.sqrt a ≤ 1 := by simpa using Real.sqrt_le_sqrt ha1
  have hroot : a ≤ Real.sqrt a := by
    have hm := mul_le_mul_of_nonneg_left hroot1 (Real.sqrt_nonneg a)
    simpa only [mul_one, ← pow_two, Real.sq_sqrt ha.le] using hm
  have hdisp : a - u ≤ a := by linarith
  have hdispS := mul_le_mul_of_nonneg_right hdisp hs0
  have hdispRoot := mul_le_mul_of_nonneg_left hroot (show 0 ≤ s by linarith)
  have hA : a ≤ s * Real.sqrt a / 32 := by
    have h32 := mul_le_mul_of_nonneg_left hroot (show (0 : ℝ) ≤ 32 by norm_num)
    have hs32 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg a)
    nlinarith
  -- The endpoint drift and parabolic correction cost at most r/4 + a.
  have hcost : ((a - u) / 2) * (z + s / 4) +
      ((u - (a - 2)) * (a - u)) / 2 ≤ s * Real.sqrt a / 4 + a := by
    have hpar : ((u - (a - 2)) * (a - u)) / 2 ≤ a := by
      have hfac2 : u - (a - 2) ≤ 2 := by linarith
      have hm := mul_le_mul_of_nonneg_right hfac2 hv
      nlinarith
    have hdrift := mul_le_mul_of_nonneg_left (show z + s / 4 ≤ s / 2 by linarith) hfrac
    have hprod := mul_le_mul_of_nonneg_right hdispS (by norm_num : (0:ℝ) ≤ 1/4)
    nlinarith
  have hbound : s * Real.sqrt a / 4 + a ≤
      3 * s * Real.sqrt a / 8 - s * Real.sqrt a / 32 := by
    nlinarith [hA, mul_nonneg hs0 (Real.sqrt_nonneg a)]
  have hrewrite : ((a - u) / 2) * (-s / 4) +
      (1 - (a - u) / 2) * z = z - ((a - u) / 2) * (z + s / 4) := by ring
  rw [hrewrite]
  nlinarith [hcost, hbound]

/-- Forward interval corrected chord stays above the initial height minus the
retained rise, for CGH `p.locreg` (KM-OUTLINE-INT, §2). -/
theorem cgh_full_width_forward_chord
    (a u s y : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hu : 0 ≤ u) (hua : u ≤ a)
    (hs : 32 ≤ s) (hy : y ≤ s / 4) :
    y - 3 * s * Real.sqrt a / 8 + s * Real.sqrt a / 32 ≤
      (1 - u / 2) * y + (u / 2) * (-s / 4) - u * (2 - u) / 2 := by
  -- Bound the displacement and show that the scale absorbs its correction.
  have hs0 : 0 ≤ s := by linarith
  have hu0 : 0 ≤ u := hu
  have hroot1 : Real.sqrt a ≤ 1 := by simpa using Real.sqrt_le_sqrt ha1
  have hroot : a ≤ Real.sqrt a := by
    have hm := mul_le_mul_of_nonneg_left hroot1 (Real.sqrt_nonneg a)
    simpa only [mul_one, ← pow_two, Real.sq_sqrt ha.le] using hm
  have hdisp : u ≤ a := hua
  have hdispS := mul_le_mul_of_nonneg_right hdisp hs0
  have hA : a ≤ s * Real.sqrt a / 32 := by
    have h32 := mul_le_mul_of_nonneg_left hroot (show (0 : ℝ) ≤ 32 by norm_num)
    have hs32 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg a)
    nlinarith
  -- Bound the parabolic correction and endpoint drift separately.
  have hpar : u * (2 - u) / 2 ≤ a := by
    have hm := mul_le_mul_of_nonneg_left (show 2 - u ≤ 2 by linarith) hu0
    nlinarith [hua]
  have hdrift : u * (y + s / 4) / 2 ≤ s * Real.sqrt a / 4 := by
    have hm := mul_le_mul_of_nonneg_left (show y + s / 4 ≤ s / 2 by linarith) hu0
    have hm2 := mul_le_mul_of_nonneg_left hroot hs0
    nlinarith
  have hbound : s * Real.sqrt a / 4 + a ≤
      3 * s * Real.sqrt a / 8 - s * Real.sqrt a / 32 := by
    nlinarith [hA, mul_nonneg hs0 (Real.sqrt_nonneg a)]
  have hrewrite : (1 - u / 2) * y + (u / 2) * (-s / 4) =
      y - u * (y + s / 4) / 2 := by ring
  rw [hrewrite]
  nlinarith [hdrift, hpar, hbound]

end KPZErgodicity
