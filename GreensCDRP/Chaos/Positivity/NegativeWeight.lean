module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Run 087 intake: pos_CA2

For negative exponents, the penalized absolute-power weight equals the power of the positive part.

Origin: Run 084 (drafting), audited in Run 087 (group IPa)
-/

open scoped ENNReal

public section

namespace GreensCDRP

theorem penalized_negative_weight_eq (p x : ℝ) (hp : p < 0) :
    (if p < 0 ∧ x ≤ 0 then (∞ : ℝ≥0∞) else ENNReal.ofReal |x| ^ p) =
      ENNReal.ofReal x ^ p := by
  by_cases hx : x ≤ 0
  · simp [hp, hx, ENNReal.ofReal_eq_zero.mpr hx, ENNReal.zero_rpow_of_neg hp]
  · simp [hx, abs_of_pos (lt_of_not_ge hx)]

end GreensCDRP

end
