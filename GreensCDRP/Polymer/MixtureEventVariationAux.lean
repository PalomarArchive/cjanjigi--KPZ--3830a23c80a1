module

public import GreensCDRP.MeasureTheory.FormalTVIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Routine integral and normalization steps for `prop:m2mbasic(v)`. -/

@[expose] public section

namespace GreensCDRP.MixtureEventVariation

open MeasureTheory Set
open scoped ENNReal

/-- In `prop:m2mbasic(v)`, integrate the variation bound in the unchanged
boundary variable. Fubini supplies integrability in the changed variable a.e. -/
theorem integral_sub_le (μ ζ₁ ζ₂ : Measure ℝ)
    [SFinite μ] [IsLocallyFiniteMeasure ζ₁] [IsLocallyFiniteMeasure ζ₂]
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hpos : ∀ p, 0 ≤ f p)
    (h₁ : Integrable f (μ.prod ζ₁)) (h₂ : Integrable f (μ.prod ζ₂)) :
    ENNReal.ofReal |(∫ p, f p ∂μ.prod ζ₁) - ∫ p, f p ∂μ.prod ζ₂| ≤
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f (y, x)) ∂formalTV ζ₂ ζ₁ ∂μ := by
  -- Subtract the two integrable outer integrals.
  rw [integral_prod f h₁, integral_prod f h₂,
    ← integral_sub h₁.integral_prod_left h₂.integral_prod_left]
  calc
    _ = ‖∫ y, ((∫ x, f (y, x) ∂ζ₁) - ∫ x, f (y, x) ∂ζ₂) ∂μ‖ₑ :=
      (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ ∫⁻ y, ‖(∫ x, f (y, x) ∂ζ₁) - ∫ x, f (y, x) ∂ζ₂‖ₑ ∂μ :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [h₁.prod_right_ae, h₂.prod_right_ae] with y hy₁ hy₂
      rw [Real.enorm_eq_ofReal_abs, abs_sub_comm]
      exact ofReal_abs_integral_sub_le_formalTV_provider ζ₂ ζ₁
        (fun x => f (y, x)) (hf.comp (measurable_const.prodMk measurable_id))
        (fun x => hpos (y, x)) hy₂ hy₁

/-- The two truncated differences encode absolute change of a finite
normalizing factor in `prop:m2mbasic(v)`. -/
theorem ofReal_abs_toReal_sub (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal |a.toReal - b.toReal| = (a - b) + (b - a) := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono hb hab)),
      neg_sub, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hb, ENNReal.ofReal_toReal ha,
      tsub_eq_zero_of_le hab, zero_add]
  · rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono ha hba)),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb,
      tsub_eq_zero_of_le hba, add_zero]

/-- Insert and subtract the crossed normalized integral, as in
`prop:m2mbasic(v)`, bounding its numerator by its partition mass. -/
theorem normalized_sub_le (a b : ℝ≥0∞) (ha : 0 < a) (ha' : a < ∞)
    (hb : 0 < b) (u v : ℝ) (hv : 0 ≤ v)
    (hvb : ENNReal.ofReal v ≤ b) (C : ℝ≥0∞)
    (hC : ENNReal.ofReal |u - v| ≤ C) :
    ENNReal.ofReal |u * a.toReal⁻¹ - v * b.toReal⁻¹| ≤
      C / a + b * ((a⁻¹ - b⁻¹) + (b⁻¹ - a⁻¹)) := by
  have haR : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha'.ne
  have hainv : ENNReal.ofReal a.toReal⁻¹ = a⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos haR, ENNReal.ofReal_toReal ha'.ne]
  have hdiff : ENNReal.ofReal |a.toReal⁻¹ - b.toReal⁻¹| =
      (a⁻¹ - b⁻¹) + (b⁻¹ - a⁻¹) := by
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv]
    exact ofReal_abs_toReal_sub _ _ (ENNReal.inv_ne_top.mpr ha.ne')
      (ENNReal.inv_ne_top.mpr hb.ne')
  -- The first change affects the numerator; the second affects its normalizer.
  calc
    _ ≤ ENNReal.ofReal (|u - v| * a.toReal⁻¹ +
        v * |a.toReal⁻¹ - b.toReal⁻¹|) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = |(u - v) * a.toReal⁻¹ + v * (a.toReal⁻¹ - b.toReal⁻¹)| := by
          congr 1
          ring
        _ ≤ |(u - v) * a.toReal⁻¹| + |v * (a.toReal⁻¹ - b.toReal⁻¹)| :=
          abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr haR.le),
          abs_of_nonneg hv]
    _ = ENNReal.ofReal |u - v| * a⁻¹ + ENNReal.ofReal v *
        ((a⁻¹ - b⁻¹) + (b⁻¹ - a⁻¹)) := by
      rw [ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr haR.le))
        (mul_nonneg hv (abs_nonneg _)), ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_mul hv, hainv, hdiff]
    _ ≤ _ := add_le_add (mul_le_mul_left hC _)
      (mul_le_mul_left hvb _)

end GreensCDRP.MixtureEventVariation

end
