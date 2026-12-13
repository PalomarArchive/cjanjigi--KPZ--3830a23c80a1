module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# Run 087 intake: pos_CA1

The absolute difference of reciprocals of positive reals equals their absolute difference divided by their product.

Origin: Run 084 (drafting), audited in Run 087 (group IPa)
-/

public section

namespace GreensCDRP

theorem abs_inv_sub_inv_of_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    |x⁻¹ - y⁻¹| = |x - y| / (x * y) := by
  have h : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by
    field_simp
  rw [h, abs_div, abs_of_pos (mul_pos hx hy), abs_sub_comm]

end GreensCDRP

end
