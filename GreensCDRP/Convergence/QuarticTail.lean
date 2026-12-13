module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The shared polynomial comparison in `prop:conv:weak`, with correction D6. -/

@[expose] public section
namespace GreensCDRP

/-- `prop:conv:weak`, D6: outside a square, the quartic weight costs exactly
`3 * M ^ (4 - p)` times the joint `p` weight. -/
theorem quartic_le_joint_weight_on_tail (p M x y : ℝ) (hp : 4 < p)
    (hM : 1 ≤ M) (hlarge : M ≤ max |x| |y|) :
    1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) ≤
      (3 * M ^ (4 - p)) * (1 + |x| ^ p + |y| ^ p) := by
  -- Compare both endpoint powers with the largest endpoint.
  let K := max |x| |y|
  have hK : 1 ≤ K := hM.trans hlarge
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hx := Real.rpow_le_rpow (abs_nonneg x) (le_max_left |x| |y|)
    (by norm_num : (0 : ℝ) ≤ 4)
  have hy := Real.rpow_le_rpow (abs_nonneg y) (le_max_right |x| |y|)
    (by norm_num : (0 : ℝ) ≤ 4)
  have hone := Real.one_le_rpow hK (by norm_num : (0 : ℝ) ≤ 4)
  have hkp : K ^ p ≤ 1 + |x| ^ p + |y| ^ p := by
    dsimp only [K]
    rw [Real.rpow_max (abs_nonneg x) (abs_nonneg y) (by linarith only [hp])]
    exact max_le (by linarith [Real.rpow_nonneg (abs_nonneg y) p])
      (by linarith [Real.rpow_nonneg (abs_nonneg x) p])
  have hdec := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hM) hlarge
    (show 4 - p ≤ 0 by linarith)
  -- Split off the higher power and use decay of the remaining negative power.
  calc
    _ ≤ 3 * K ^ (4 : ℝ) := by linarith only [hx, hy, hone]
    _ = 3 * (K ^ (4 - p) * K ^ p) := by
      rw [← Real.rpow_add hKpos, sub_add_cancel]
    _ ≤ (3 * M ^ (4 - p)) * (1 + |x| ^ p + |y| ^ p) := by
      calc
        _ ≤ 3 * (M ^ (4 - p) * (1 + |x| ^ p + |y| ^ p)) := by
          gcongr
        _ = _ := by ring

/-- `prop:conv:weak`, D6: the joint higher moment dominates the quartic weight. -/
theorem quartic_le_joint_weight (p x y : ℝ) (hp : 4 < p) :
    1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) ≤
      3 * (1 + |x| ^ p + |y| ^ p) := by
  -- Use the tail estimate at radius one; inside the square each quartic power is at most one.
  by_cases hlarge : 1 ≤ max |x| |y|
  · simpa only [Real.one_rpow, mul_one] using
      quartic_le_joint_weight_on_tail p 1 x y hp le_rfl hlarge
  · have hsmall := lt_of_not_ge hlarge
    have hx := Real.rpow_le_rpow (abs_nonneg x)
      ((le_max_left |x| |y|).trans hsmall.le) (by norm_num : (0 : ℝ) ≤ 4)
    have hy := Real.rpow_le_rpow (abs_nonneg y)
      ((le_max_right |x| |y|).trans hsmall.le) (by norm_num : (0 : ℝ) ≤ 4)
    simp only [Real.one_rpow] at hx hy
    linarith [Real.rpow_nonneg (abs_nonneg x) p, Real.rpow_nonneg (abs_nonneg y) p]

end GreensCDRP
