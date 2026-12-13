module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Exponent selection for the mixture Hölder estimate

The choice below implements the approved correction L16 in `prop:conv:weak`.
-/

@[expose] public section

namespace GreensCDRP

/-- In `prop:conv:weak`, correction L16, the threshold above 24 allows positive
Hölder and moment parameters whose total spatial degree is below `p`. -/
theorem exists_mixture_holder_exponents (p : ℝ) (hp : 24 < p) :
    ∃ η ε : ℝ, η ∈ Set.Ioo 0 (1 / 2) ∧ ε ∈ Set.Ioo 0 1 ∧
      (4 + 2 * ε) / (1 - 2 * η) + 20 < p := by
  -- Choose a positive parameter small relative to both the available slack and one.
  let d := min ((p - 24) / (4 * p)) (1 / 4)
  have hp₀ : 0 < p := by linarith only [hp]
  have hd : 0 < d := lt_min (div_pos (by linarith only [hp])
    (mul_pos (by norm_num) hp₀)) (by norm_num)
  have hd₁ : d ≤ (p - 24) / (4 * p) := min_le_left _ _
  have hd₂ : d ≤ 1 / 4 := min_le_right _ _
  have hslack : d * (4 * p) ≤ p - 24 :=
    (le_div_iff₀ (mul_pos (by norm_num) hp₀)).mp hd₁
  have hden : 0 < 1 - 2 * d := by linarith only [hd₂]
  -- Use the same small parameter for both exponents, then clear the positive denominator.
  refine ⟨d, d, ⟨hd, by linarith only [hd₂]⟩,
    ⟨hd, by linarith only [hd₂]⟩, ?_⟩
  rw [← lt_sub_iff_add_lt]
  apply (div_lt_iff₀ hden).2
  nlinarith only [hp, hd, hslack]

/-- The endpoint polynomial step in `prop:conv:weak`, with correction L16:
the quartic Green bound and the Hölder moment cost at most the joint `p` weight. -/
theorem mixture_holder_endpoint_weight_le (p q x y : ℝ) (hq : 0 ≤ q)
    (hqp : q + 4 ≤ p) :
    (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
      (1 + |x| ^ q + |y| ^ q) ≤ 9 * (1 + |x| ^ p + |y| ^ p) := by
  -- Bound each polynomial by three times a power of the largest endpoint or one.
  let K := max 1 (max |x| |y|)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hx : |x| ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hy : |y| ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hpoly (r : ℝ) (hr : 0 ≤ r) :
      1 + |x| ^ r + |y| ^ r ≤ 3 * K ^ r := by
    have hxr := Real.rpow_le_rpow (abs_nonneg x) hx hr
    have hyr := Real.rpow_le_rpow (abs_nonneg y) hy hr
    have h₁ := Real.one_le_rpow hK hr
    linarith only [hxr, hyr, h₁]
  have hp : 0 ≤ p := by linarith only [hq, hqp]
  have hKp : K ^ p ≤ 1 + |x| ^ p + |y| ^ p := by
    dsimp only [K]
    rw [Real.rpow_max (by norm_num : (0 : ℝ) ≤ 1)
      (le_trans (abs_nonneg x) (le_max_left _ _)) hp,
      Real.one_rpow, Real.rpow_max (abs_nonneg x) (abs_nonneg y) hp]
    exact max_le
      (by linarith [Real.rpow_nonneg (abs_nonneg x) p,
        Real.rpow_nonneg (abs_nonneg y) p])
      (max_le (by linarith [Real.rpow_nonneg (abs_nonneg y) p])
        (by linarith [Real.rpow_nonneg (abs_nonneg x) p]))
  -- Combine the powers and spend the remaining exponent slack.
  calc
    _ ≤ (3 * K ^ (4 : ℝ)) * (3 * K ^ q) :=
      mul_le_mul (hpoly 4 (by norm_num)) (hpoly q hq)
        (by positivity) (by positivity)
    _ = 9 * K ^ (q + 4) := by rw [add_comm q 4, Real.rpow_add hKpos]; ring
    _ ≤ 9 * K ^ p := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK hqp)
        (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hKp (by norm_num)

end GreensCDRP
