module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Weighted strict comparisons on complementary half-lines. -/

@[expose] public section

open MeasureTheory Set Filter

namespace PathLaws

private theorem integral_pos_of_weight
    {μ : Measure ℝ} {g w : ℝ → ℝ}
    (hg : Integrable g μ) (hw : 0 < ∫ x, w x ∂μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ g x ∧ (g x = 0 → w x = 0)) :
    0 < ∫ x, g x ∂μ := by
  have hn : 0 ≤ᵐ[μ] g := hpos.mono fun _ h => h.1
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro heq
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hg).mp heq.symm
  have hwz : w =ᵐ[μ] 0 := by
    filter_upwards [hpos, hz] with x hx hzx
    exact hx.2 hzx
  have : (∫ x, w x ∂μ) = 0 := by
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hwz
  exact hw.ne' this

/-- Strictly increasing ratios give strict weighted half-line comparisons.
This is the deterministic integration step in `comp` and `comp2`. -/
theorem strict_halfLine_ratios
    (A B f : ℝ → ℝ) (c : ℝ)
    (hB : ∀ x, 0 < B x)
    (hf : ∀ x, 0 ≤ f x)
    (hmono : StrictMono (fun x => A x / B x))
    (hI : ∀ S : Set ℝ, S = Iic c ∨ S = Ici c →
      IntegrableOn (fun x => A x * f x) S volume ∧
      IntegrableOn (fun x => B x * f x) S volume ∧
      0 < ∫ x in S, B x * f x) :
    (∫ x in Iic c, A x * f x) /
        (∫ x in Iic c, B x * f x) < A c / B c ∧
    A c / B c <
      (∫ x in Ici c, A x * f x) /
        (∫ x in Ici c, B x * f x) := by
  obtain ⟨hAL, hBL, hL⟩ := hI (Iic c) (Or.inl rfl)
  obtain ⟨hAR, hBR, hR⟩ := hI (Ici c) (Or.inr rfl)
  -- The endpoint has zero Lebesgue mass, including after restriction.
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
    rw [ae_iff]
    simp only [not_not]
    change volume {c} = 0
    exact measure_singleton c
  -- On the left, the difference is nonnegative and vanishes only with the weight.
  have hleft : 0 < ∫ x in Iic c, (A c / B c) * (B x * f x) - A x * f x := by
    apply integral_pos_of_weight ((hBL.const_mul _).sub hAL) hL
    filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_le hne] with x hx hxc
    have hlt := hmono (lt_of_le_of_ne hx hxc)
    have hd : 0 < (A c / B c) * B x - A x := by
      have := (div_lt_iff₀ (hB x)).mp hlt
      linarith
    have hid : (A c / B c) * (B x * f x) - A x * f x =
        ((A c / B c) * B x - A x) * f x := by ring
    simp only [Pi.sub_apply]
    rw [hid]
    refine ⟨mul_nonneg hd.le (hf x), ?_⟩
    intro hz
    have : f x = 0 := (mul_eq_zero.mp hz).resolve_left hd.ne'
    rw [this, mul_zero]
  -- On the right, the opposite difference has the same strict positivity property.
  have hright : 0 < ∫ x in Ici c, A x * f x - (A c / B c) * (B x * f x) := by
    apply integral_pos_of_weight (hAR.sub (hBR.const_mul _)) hR
    filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_le hne] with x hx hxc
    have hlt := hmono (lt_of_le_of_ne hx (Ne.symm hxc))
    have hd : 0 < A x - (A c / B c) * B x := by
      have := (lt_div_iff₀ (hB x)).mp hlt
      linarith
    have hid : A x * f x - (A c / B c) * (B x * f x) =
        (A x - (A c / B c) * B x) * f x := by ring
    simp only [Pi.sub_apply]
    rw [hid]
    refine ⟨mul_nonneg hd.le (hf x), ?_⟩
    intro hz
    have : f x = 0 := (mul_eq_zero.mp hz).resolve_left hd.ne'
    rw [this, mul_zero]
  -- Integrate the differences and divide by the positive denominator masses.
  rw [integral_sub (hBL.const_mul _) hAL, integral_const_mul] at hleft
  rw [integral_sub hAR (hBR.const_mul _), integral_const_mul] at hright
  exact ⟨(div_lt_iff₀ hL).mpr (sub_pos.mp hleft),
    (lt_div_iff₀ hR).mpr (sub_pos.mp hright)⟩

end PathLaws
