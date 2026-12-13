module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Run 087 intake: pos_CA3

The overlap parameter is nonnegative and uniformly bounded on bounded temperature and duration ranges.

Origin: Run 084 (drafting), audited in Run 087 (group IPa)
-/

public section

namespace GreensCDRP

theorem overlap_parameter_le (B T τ β : ℝ)
    (hτT : τ ≤ T) (hβ : |β| ≤ B) :
    0 ≤ β ^ 2 * Real.sqrt τ / 2 ∧
      β ^ 2 * Real.sqrt τ / 2 ≤ 1 + B ^ 2 * Real.sqrt T / 2 := by
  have hb := abs_le.mp hβ
  have hsq : β ^ 2 ≤ B ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ B + β by linarith)]
  have hm := mul_le_mul hsq (Real.sqrt_le_sqrt hτT)
    (Real.sqrt_nonneg τ) (sq_nonneg B)
  constructor
  · positivity
  · linarith

end GreensCDRP

end
